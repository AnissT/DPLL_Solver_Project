open List

(** Ce fichier contient les fonctions à compléter. *)

(** Fonctions utilitaires. *)

(** filter_map : ('a -> 'b option) -> 'a list -> 'b list
   disponible depuis la version 4.08.0 de OCaml dans le module List :
   pour chaque élément de `list', appliquer `filter' :
   - si le résultat est `Some e', ajouter `e' au résultat ;
   - si le résultat est `None', ne rien y ajouter.
   Attention, cette implémentation inverse l'ordre de la liste *)
let filter_map filter list =
  let rec aux list ret =
    match list with
    | []   -> ret
    | h::t -> match (filter h) with
      | None   -> aux t ret
      | Some e -> aux t (e::ret)
  in aux list []

(* Ceci est un exemple de test unitaire pour la fonction filter_map. *)
let%test "filter_map" =
  (filter_map (fun x -> if x mod 2 = 0 then Some (x * 2) else None) [1; 2; 3; 4]) = [8; 4]

(* Voici d'autres exemples de tests unitaires dont vous pouvez vous inspirer pour tester vos fonctions. *)
let rec big_list n acc =
  if n <= 0 then acc else big_list (n-1) (n::acc)

(* On teste d'abord sur une petite liste.*)
let %test "length vide" = (length [] = 0)
let %test "length 1" = (length [1] = 1)
let %test "length 3" = (length [1;2;3] = 3)
(* Puis sur une grande liste pour vérifier qu'il n'y a pas de débordement de pile. *)
let %test "length big" = let big = 10000000 in (length (big_list big []) = big)


(** Voici une proposition de types pour une implémentation simple.
    Vous pouvez éventuellement changer les types dans un deuxième temps. *)
type literal = int
type clause = literal list
type cnf = clause list
type interpretation = int list
type resultat = Sat of interpretation | Unsat

(** Avec ce choix de type cette fonction est l'identité. *)
let cnf_of_int_list_list (l: int list list) : cnf = l

(** print_modele : resultat -> unit afficher le résultat *)
let print_modele: resultat -> unit = function
  | Unsat   -> print_string "UNSAT\n"
  | Sat modele -> print_string "SAT\n";
     let modele_trie = sort (fun i j -> (abs i) - (abs j)) modele in
     List.iter (fun i -> print_int i; print_string " ") modele_trie;
     print_string "0\n"


(** simplifie : literal -> cnf -> cnf 
   applique la simplification de l'ensemble des clauses en mettant
   le littéral l à vrai 
    Simplifie une formule CNF en assignant le littéral [l] à vrai.

    Pour chaque clause de la CNF :
    - Si la clause contient [l], elle est déjà satisfaite -> on la supprime.
    - Sinon, on retire le littéral négatif [-l] de la clause, 
      car il ne peut plus être vrai.
    
    Renvoie la nouvelle CNF simplifiée.*)
let simplifie l clauses =
  (* à compléter *)
  let neg = -l in
  (*** renvoie None si la clause est satisfaite par [l], sinon Some c' sans [-l] **)
  let simplifie_clause (clause : clause) = if (List.mem l clause) then None else Some(List.filter (fun x -> not(x = neg)) clause) in
  List.rev(filter_map simplifie_clause clauses)

(* Test 1 : clause satisfaite *)
(* La première clause [1;2] contient le littéral 1 -> elle est satisfaite et on la supprime .
   Les autres clauses sont simplifiées en enlevant -1 s'il est présent. *)
let %test "simplifie_clause_satisfaite" =
  simplifie 1 [[1;2]; [3;-1]; [2;3]] = [[3]; [2;3]]

(* Test 2 : suppression du littéral négatif *)
(* Les clauses contenant -1 doivent être simplifiées en enlevant -1.
   Les clauses ne contenant pas 1 ou -1 restent les mêmes. *)
let %test "simplifie_enleve_negatif" =
  simplifie 1 [[-1;2]; [3;-1]; [2;3]] = [[2]; [3]; [2;3]]

(* Test 3 : pas de modification *)
(* Aucune clause ne contient 1 ou -1 -> la CNF reste inchangée. *)
let %test "simplifie_sans_rien_faire" =
  simplifie 1 [[2;3]; [3;4]] = [[2;3]; [3;4]]

(* Test 4 : mélange de suppression et de simplification *)
(* La clause [1;-2] est satisfaite -> disparaît.
   La clause [2;-1] contient -1 -> le littéral -1 est retiré.
   La clause [3] reste inchangée. *)
let %test "simplifie_mixte" =
  simplifie 1 [[1;-2]; [2;-1]; [3]] = [[2]; [3]]



(** solveur_split_rec : cnf -> interpretation -> resultat
   exemple d'utilisation de `simplifie' cette fonction ne doit pas être modifiée, sauf si vous changez 
   le type de la fonction simplifie *)
let rec solveur_split_rec clauses interpretation =
  (* l'ensemble vide de clauses est satisfiable *)
  if clauses = [] then Sat interpretation else
  (* la clause vide n'est jamais satisfiable *)
  if mem [] clauses then Unsat else
  (* branchement *) 
  let l = hd (hd clauses) in
  let branche = solveur_split_rec (simplifie l clauses) (l::interpretation) in
  match branche with
  | Unsat -> solveur_split_rec (simplifie (-l) clauses) ((-l)::interpretation)
  | _    -> branche

let solveur_split clauses = solveur_split_rec clauses []

(** Solveur dpll récursif *)

(** pur : cnf -> literal option
    - si `clauses' contient au moins un littéral pur, retourne
      ce littéral ;
    - sinon renvoie None *)
(**
  [pur clauses] cherche un littéral pur dans la CNF :
  - on aplatit toutes les clauses en une seule liste de littéraux ;
  - on parcourt cette liste pour trouver un littéral l tel que
    son opposé (-l) n'apparaisse pas ;
  - si un tel littéral est trouvé, on retourne Some l ;
  - sinon, on retourne None.
**)
let pur clauses =
  let clauses_flatten = List.flatten clauses in
  try
    Some (List.find (fun l -> not (List.mem (-l) clauses_flatten)) clauses_flatten)
  with Not_found ->
    None

(* Test 1 : CNF vide => pas de littéral pur *)
let %test "pur_1_vide" =
  pur [] = None

(* Test 2 : CNF sans littéral pur *)
let %test "pur_2_aucun" =
  pur [[1; -1]; [2; -2]] = None

(* Test 3 : CNF avec un littéral pur positif *)
let %test "pur_3_simple_pos" =
  pur [[1; 2]; [2; 3]] = Some 1

(* Test 4 : CNF avec un littéral pur négatif *)
let %test "pur_4_simple_neg" =
  pur [[-1; 2]; [2; 3]] = Some (-1)

(* Test 5 : CNF avec plusieurs littéraux purs => renvoie le premier rencontré *)
let %test "pur_5_multiple" =
  pur [[1; 2]; [3]; [4]] = Some 1



(** unitaire : cnf -> literal option
    - si `clauses' contient au moins une clause unitaire, retourne
      le littéral de cette clause unitaire ;
    - sinon renvoie None *)
    (**Parcourt une formule en CNF (liste de clauses) et retourne 
    le littéral de la première clause unitaire rencontrée, 
    c’est-à-dire une clause contenant exactement un seul littéral.
    Si aucune clause unitaire n’est trouvée, retourne None.*)
let unitaire clauses =
  let rec aux l = 
    match l with
    | [] -> None
    | x :: xs ->
        match x with
        | [j] -> Some j  (* clause unitaire trouvée *)
        | _ -> aux xs        (* sinon, on continue avec le reste *)
  in
  aux clauses  
  
(* Test 1 : CNF vide *)
(* On teste le cas où la formule est vide. Il n'y a donc aucune clause unitaire,
   la fonction doit renvoyer None. *)
let %test "unitaire_vide" =
  unitaire [] = None

(* Test 2 : CNF sans clause unitaire *)
(* Ici, toutes les clauses contiennent plusieurs littéraux. La fonction ne doit
   trouver aucun littéral unitaire et renvoyer None. *)
let %test "unitaire_aucune" =
  unitaire [[1;2]; [2;3]; [-1;3]] = None

(* Test 3 : CNF avec une clause unitaire *)
(* La deuxième clause est [3], donc le littéral 3 doit être identifié comme unitaire
   et retourné par la fonction. *)
let %test "unitaire_simple" =
  unitaire [[1;2]; [3]; [-1;3]] = Some 3

(* Test 4 : CNF avec plusieurs clauses, la première unitaire est détectée *)
(* La première clause unitaire rencontrée est [5]. La fonction doit donc renvoyer 5. *)
let %test "unitaire_premiere" =
  unitaire [[5]; [1;2]; [3;4]] = Some 5

(* Test 5 : CNF avec plusieurs clauses unitaires, retourne la première rencontrée *)
(* La fonction doit identifier la première clause unitaire ([3]) et ignorer les suivantes ([4]). *)
let %test "unitaire_multiple" =
  unitaire [[1;2]; [3]; [4]] = Some 3

(** solveur_dpll_rec : cnf -> interpretation -> resultat *)
(**
    Résout une formule CNF en utilisant l'algorithme DPLL récursif.

    Algorithme :
    1. Cas de base :
       - Si toutes les clauses ont été satisfaites (CNF vide), renvoyer Sat avec l'interprétation.
       - Si une clause vide apparaît, la CNF est insatisfiable -> renvoyer Unsat.
    2. Simplifications avant branchement :
       - Chercher un littéral unitaire  et l'utiliser.
       - Sinon, chercher un littéral pur  et l'utiliser.
       - Si un littéral unitaire ou pur est trouvé, simplifier la CNF en supposant ce littéral vrai et poursuivre récursivement.
    3. Branchement classique :
       - Si aucun littéral unitaire ou pur n’est trouvé, choisir un littéral ( on prend le premier de la CNF).
       - Tenter de résoudre en supposant le littéral vrai ; si échec, essayer son opposé.
    4. Retourner le résultat satisfiable dès qu'une branche réussit, ou Unsat si toutes échouent.
*)
let rec solveur_dpll_rec clauses interpretation =
  if clauses = [] then Sat interpretation
  else if List.mem [] clauses then Unsat
  else
    let l_opt = match unitaire clauses with
     Some l -> Some l |
     None -> pur clauses
    in
    match l_opt with
    | Some l -> solveur_dpll_rec (simplifie l clauses) (l::interpretation)
    | None -> let l = List.hd (List.hd clauses) in
                match solveur_dpll_rec (simplifie l clauses) (l::interpretation) with
                  | Unsat -> solveur_dpll_rec (simplifie (-l) clauses) ((-l)::interpretation)
                  | res -> res

let solveur_dpll clauses = solveur_dpll_rec clauses []
