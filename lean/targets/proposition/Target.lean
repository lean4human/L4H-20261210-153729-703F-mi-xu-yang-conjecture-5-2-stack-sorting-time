import Mathlib.Data.List.Sublists

/-- Two words have the same pattern when their pairwise comparisons agree. -/
private def miXuYangSamePattern (u sigma : List Nat) : Bool :=
  u.length == sigma.length &&
    (List.range u.length).all (fun i =>
      (List.range u.length).all (fun j =>
        decide (u[i]! < u[j]! ↔ sigma[i]! < sigma[j]!)))

private def miXuYangContainsBool (pi sigma : List Nat) : Bool :=
  pi.sublists.any fun u => miXuYangSamePattern u sigma

/-- Pattern containment uses subsequences with the same relative order. -/
private def miXuYangContains (pi sigma : List Nat) : Prop :=
  miXuYangContainsBool pi sigma = true

/-- Count the distinct members of T that occur as patterns in the stack. -/
private def miXuYangTkAvoiding (T : List (List Nat)) (k : Nat) (w : List Nat) : Prop :=
  (T.dedup.filter fun sigma => miXuYangContainsBool w sigma).length ≤ k

private instance miXuYangDecidableTkAvoiding (T : List (List Nat)) (k : Nat) (w : List Nat) :
    Decidable (miXuYangTkAvoiding T k w) := by
  unfold miXuYangTkAvoiding
  infer_instance

private def miXuYangPushInput (T : List (List Nat)) (k x : Nat) :
    List Nat → List Nat × List Nat
  | [] => ([], [x])
  | stack@(a :: rest) =>
      if miXuYangTkAvoiding T k (x :: stack) then
        ([], x :: stack)
      else
        let r := miXuYangPushInput T k x rest
        (a :: r.1, r.2)

/-- Read the stack top-first. Pop until the next input can be pushed, then flush the stack once the input is empty. -/
private def miXuYangStackRun (T : List (List Nat)) (k : Nat) (stack input : List Nat) : List Nat :=
  match input with
  | [] => stack
  | x :: xs =>
      let r := miXuYangPushInput T k x stack
      r.1 ++ miXuYangStackRun T k r.2 xs

/-- West's map uses a stack that avoids 21. -/
private def miXuYangWestSort (pi : List Nat) : List Nat :=
  miXuYangStackRun [[2, 1]] 0 [] pi

/-- The partial map allows at most one of the patterns 12 and 21 in the stack. -/
private def miXuYangPartialSort (pi : List Nat) : List Nat :=
  miXuYangStackRun [[1, 2], [2, 1]] 1 [] pi

/-- The first iterate that reaches the identity has index j. -/
private def miXuYangTakesSorts (pi : List Nat) (j : Nat) : Prop :=
  (fun w => miXuYangWestSort (miXuYangPartialSort w))^[j] pi = List.range' 1 pi.length ∧
    ∀ i < j, (fun w => miXuYangWestSort (miXuYangPartialSort w))^[i] pi ≠ List.range' 1 pi.length

/-- The middle entries are a permutation of 3 through n - 1 that avoids 213. -/
private def miXuYangExtremalForm (n : Nat) (pi : List Nat) : Prop :=
  ∃ sigma : List Nat,
    pi = 2 :: sigma ++ [1, n] ∧
      sigma.Perm (List.range' 3 (n - 3)) ∧
        ¬ miXuYangContains sigma [2, 1, 3]

def wishpool_target_prop : Prop :=
  ∀ n : Nat, 3 ≤ n → ∀ pi : List Nat,
    pi.Perm (List.range' 1 n) →
      (miXuYangTakesSorts pi (2 * n - 5) ↔ miXuYangExtremalForm n pi)
