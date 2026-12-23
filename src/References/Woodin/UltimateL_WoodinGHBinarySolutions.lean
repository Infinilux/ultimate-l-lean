import UltimateL_WoodinGHFamilyDescent

/-! Lack of a deciding subfamily has a concrete consequence. At every
finite stage both signs of a new old-real query are realised by actual
solutions. Build a binary tree of refinements, without assuming that
a single solution realises an infinite path. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Maximality
open UltimateL.Intro.Remark44.Bounded
open UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "H" => hod_model_l Z

structure GhQueryFamily (r : H.Domain) (R : M.Domain) (goal : M.Domain → Prop) where
  arity : Nat
  args : Fin arity → H.Domain
  old : ∀ i, H.mem (args i) r
  pin : Rt_form_m arity
  inhabited : ∃ E, M.MemberSubset E R ∧ Rt_truth_d E R pin (Subtype.val ∘ args)
  sound : ∀ E, M.MemberSubset E R → Rt_truth_d E R pin (Subtype.val ∘ args) → goal E

variable {r : H.Domain} {R : M.Domain} {goal : M.Domain → Prop}

def GhFits (a : GhQueryFamily Z r R goal) (E : M.Domain) : Prop :=
  M.MemberSubset E R ∧ Rt_truth_d E R a.pin (Subtype.val ∘ a.args)

theorem gh_split_old (a : GhQueryFamily Z r R goal)
    (bad : ¬ GhDecidesOld Z r R a.args a.pin) :
    ∃ b, H.mem b r ∧ ∀ bit : Bool, ∃ E, GhFits Z a E ∧ (M.mem b.val E ↔ bit = true) := by
  apply Classical.byContradiction
  intro no
  apply bad
  intro E F es fs he hf b br
  have same (A B : M.Domain) (ha : GhFits Z a A) (hb : GhFits Z a B)
      (ba : M.mem b.val A) : M.mem b.val B := by
    apply Classical.byContradiction
    intro bb
    apply no
    refine ⟨b,br,?_⟩
    intro bit
    cases bit with
    | false => exact ⟨B,hb,iff_of_false bb (by decide)⟩
    | true => exact ⟨A,ha,iff_of_true ba rfl⟩
  exact ⟨same E F ⟨es,he⟩ ⟨fs,hf⟩,same F E ⟨fs,hf⟩ ⟨es,he⟩⟩

theorem gh_refine_old_query (a : GhQueryFamily Z r R goal)
    (b : H.Domain) (br : H.mem b r) (bit : Bool)
    (ne : ∃ E, GhFits Z a E ∧ (M.mem b.val E ↔ bit = true)) :
    ∃ c : GhQueryFamily Z r R goal, ∀ E, GhFits Z c E ↔
      GhFits Z a E ∧ (M.mem b.val E ↔ bit = true) := by
  let v : Fin (a.arity+1) → H.Domain := Fin.cases b a.args
  let sign : Rt_form_m (a.arity+1) := if bit then .holds 0 else .neg (.holds 0)
  let p := Rt_form_m.conj (kc_rt_rename_m a.pin Fin.succ) sign
  have read E : Rt_truth_d E R p (Subtype.val ∘ v) ↔
      Rt_truth_d E R a.pin (Subtype.val ∘ a.args) ∧ (M.mem b.val E ↔ bit = true) := by
    have same : (Subtype.val ∘ v) ∘ Fin.succ = Subtype.val ∘ a.args := funext fun _ => rfl
    refine and_congr ((kc_rt_rename_truth_l a.pin Fin.succ E R (Subtype.val ∘ v)).trans
      (Iff.of_eq (congrArg (Rt_truth_d E R a.pin) same))) ?_
    cases bit <;> simp [sign,Rt_truth_d,v] <;> rfl
  obtain ⟨E,⟨es,he⟩,be⟩ := ne
  refine ⟨⟨a.arity+1,v,Fin.cases br a.old,p,⟨E,es,(read E).mpr ⟨he,be⟩⟩,
    fun F fs hf => a.sound F fs ((read F).mp hf).1⟩,?_⟩
  intro F
  exact (and_congr Iff.rfl (read F)).trans and_assoc.symm

/-- The tree is external. All nodes carry genuine internal solutions.
A descendant must retain every earlier signed decision. -/
def GhBinarySolutions (r : H.Domain) (R : M.Domain) (goal : M.Domain → Prop) : Prop :=
  ∃ (b : List Bool → H.Domain) (E : List Bool → M.Domain),
    (∀ s, H.mem (b s) r ∧ M.MemberSubset (E s) R ∧ goal (E s)) ∧
    ∀ (s t : List Bool) (bit : Bool), M.mem (b s).val (E (t ++ (bit :: s))) ↔ bit = true

theorem gh_binary_solutions (root : GhQueryFamily Z r R goal)
    (bad : ∀ a : GhQueryFamily Z r R goal, ¬ GhDecidesOld Z r R a.args a.pin) :
    GhBinarySolutions Z r R goal := by
  classical
  let A := GhQueryFamily Z r R goal
  have split (a : A) := gh_split_old Z a (bad a)
  let point (a : A) := (split a).choose
  have p (a : A) := (split a).choose_spec
  have step (a : A) (bit : Bool) :=
    gh_refine_old_query Z a (point a) (p a).1 bit ((p a).2 bit)
  let node : List Bool → A := List.foldr (fun bit a => (step a bit).choose) root
  have edge (s : List Bool) (bit : Bool) (E) :
      GhFits Z (node (bit :: s)) E ↔ GhFits Z (node s) E ∧
        (M.mem (point (node s)).val E ↔ bit = true) :=
    (step (node s) bit).choose_spec E
  have forget (s t : List Bool) (E) : GhFits Z (node (t ++ s)) E → GhFits Z (node s) E := by
    induction t with
    | nil => exact id
    | cons bit t ih => exact fun h => ih ((edge (t ++ s) bit E).mp h).1
  let chosen (s) := (node s).inhabited.choose
  have fit s : GhFits Z (node s) (chosen s) := (node s).inhabited.choose_spec
  refine ⟨fun s => point (node s),chosen,fun s => ⟨(p (node s)).1,(fit s).1,
    (node s).sound _ (fit s).1 (fit s).2⟩,?_⟩
  intro s t bit
  exact ((edge s bit _).mp (forget (bit :: s) t _ (fit _))).2

#print axioms gh_split_old
#print axioms gh_refine_old_query
#print axioms gh_binary_solutions
end UltimateL.Intro.RankMarker
