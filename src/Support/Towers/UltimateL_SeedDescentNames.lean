import UltimateL_SeedDescent
import UltimateL_PrelimInternalTransfer

/-!
# Forcing a bad set of representatives

The four names are ordered as the ground window, generic, ground
comparison table, and the set with no minimum. Only one common
condition is needed. The Δ₀ transfer uses subset lifting and does not
assume external well-foundedness of either model.
-/
namespace UltimateL.Seed
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.CollapseTrace
universe u v w
variable {M : Structure.{u}} {N : Structure.{v}} {D : Structure.{w}}

structure ForcedDescent (M : Structure) (P R p b X T : M.Domain)
    (t : Fin 4 → M.Domain) : Prop where
  base : M.mem b P
  below : Entry_d M p b R
  names : ∀ i, Name_d M P (t i)
  rank : Check_d M b X (t 0)
  generic : Gname_d P b (t 1)
  table : Check_d M b T (t 2)
  force : Forces_d M P R P descentCode (descentEnv M t) p

variable (Z : M.Models ZF) {P R p b X T : M.Domain} {t : Fin 4 → M.Domain}

theorem descent_names (h : ∀ i, Name_d M P (t i)) (v : Term 4) :
    Name_d M P (v.eval (descentEnv M t)) := by
  cases v with
  | bound i => exact h i
  | free _ => exact h 0

section
variable (O : Cond_order_d M P R P) {G : M.Domain → Prop}
    (gen : Generic_d M P R P G)
    (e : M.Domain → (extension_l M Z P R P G).Domain)
    (ground : ∀ x, Gval_d M P R P G x (e x))
local notation "E" => extension_l M Z P R P G
include Z O gen e ground

theorem force_descent {H S : (E).Domain}
    (hH : ∀ y, (E).mem y H ↔ ∃ r, G r ∧ e r = y) (hb : G b)
    (bad : Descent (e X) H (e T) S) :
    ∃ q, ∃ v : Fin 4 → M.Domain, G q ∧ ForcedDescent M P R q b X T v := by
  have bp := (gen.proper b hb).1
  obtain ⟨x₀,c₀,_,_⟩ := zf_check_l M Z bp X
  obtain ⟨x₁,c₁⟩ := gname_exists_l Z bp
  obtain ⟨x₂,c₂,_,_⟩ := zf_check_l M Z bp T
  obtain ⟨x₃,_,v₃⟩ := value_name_l S
  have ck := generic_checks Z O gen e ground hb
  have ex := extension_ext_l O Z gen
  have v₁ : Qval_d M P R P G x₁ H := by
    obtain ⟨H',v⟩ := name_value_l (R:=R) (z:=P) (U:=G) c₁.1
    have eq := ex.eq_of_same_members H H' (fun y =>
      (hH y).trans (gname_value_l Z O gen c₁ v e ck y).symm)
    exact eq.symm ▸ v
  let names : Fin 4 → M.Domain := Fin.cases x₀ (Fin.cases x₁ (Fin.cases x₂ (fun _ => x₃)))
  let vals : Fin 4 → (E).Domain := Fin.cases (e X) (Fin.cases H (Fin.cases (e T) (fun _ => S)))
  have val : ∀ i, Qval_d M P R P G (names i) (vals i) :=
    Fin.cases (ck X x₀ c₀) (Fin.cases v₁ (Fin.cases (ck T x₂ c₂) (fun _ => v₃)))
  have named : ∀ i, Name_d M P (names i) := fun i => qval_name_l (val i)
  obtain ⟨a,ha,forced⟩ := (forcing_closed_truth_l Z O gen descentCode descent_closed
    (descentEnv M names) (descentEnv E vals) val).mpr ((descentCode_sat ex vals).mpr bad)
  obtain ⟨q,hq,qa,qb⟩ := gen.directed a b ha hb
  refine ⟨q,names,hq,⟨bp,qb,named,c₀,c₁,c₂,?_⟩⟩
  exact (forces_regular_l O Z descentCode _ (descent_names named)).1 a q
    (gen.proper a ha).1 ⟨(gen.proper q hq).1,(gen.proper q hq).2,qa⟩ forced

theorem ForcedDescent.read (h : ForcedDescent M P R p b X T t) (hp : G p) :
    ∃ H S : (E).Domain, (∀ y, (E).mem y H ↔ ∃ r, G r ∧ e r = y) ∧
      Descent (e X) H (e T) S := by
  have hb := gen.upward p b hp h.base h.below
  have ck := generic_checks Z O gen e ground hb
  have vals : ∀ i, ∃ x : (E).Domain, Qval_d M P R P G (t i) x :=
    fun i => name_value_l (h.names i)
  let v := fun i => Classical.choose (vals i)
  have vv : ∀ i, Qval_d M P R P G (t i) (v i) := fun i => Classical.choose_spec (vals i)
  have sat := (forcing_closed_truth_l Z O gen descentCode descent_closed
    (descentEnv M t) (descentEnv E v) vv).mp ⟨p,hp,h.force⟩
  have bad := (descentCode_sat (extension_ext_l O Z gen) v).mp sat
  rw [qval_unique_l (vv 0) (ck X _ h.rank), qval_unique_l (vv 2) (ck T _ h.table)] at bad
  exact ⟨v 1,v 3,gname_value_l Z O gen h.generic (vv 1) e ck,bad⟩
end

section
variable (Y : N.Models ZF) (H : D.Models ZF)
    (j : M.Domain → N.Domain) (el : Pe_d (M:=M) (N:=N) j)
    (e : N.Domain → D.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, D.mem y (e a) ↔ ∃ x, N.mem x a ∧ e x = y)
    (sub : SubsetLift N D e)

include Z Y el
theorem elementary_descent (a : ForcedDescent N (j P) (j R) (j p) (j b)
    (j X) (j T) (fun i => j (t i))) : ForcedDescent M P R p b X T t :=
  ⟨(elementary_mem el).mp a.base, (elementary_edge Z Y j el).mpr a.below,
    fun i => (elementary_name Z Y j el).mpr (a.names i),
    (elementary_check Z Y j el).mpr a.rank, (elementary_gname Z Y j el).mpr a.generic,
    (elementary_check Z Y j el).mpr a.table,
    (elementary_force j el descentCode descent_closed (descentEnv M t)).mpr a.force⟩

include H ei ef sub
omit Z el in
theorem pull_descent {A r q d L S : N.Domain} {v : Fin 4 → N.Domain}
    (O : Cond_order_d N A r A) (O' : Cond_order_d D (e A) (e r) (e A))
    (hq : N.mem q A) (ne : q ≠ A)
    (a : ForcedDescent D (e A) (e r) (e q) (e d) (e L) (e S)
      (fun i => e (v i))) : ForcedDescent N A r q d L S v := by
  have names : ∀ i, Name_d N A (v i) := fun i => internal_name Y H e ei ef sub (a.names i)
  exact ⟨(image_member_l e ei ef).mp a.base,
    (image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP Y)) H.1 q d r).mpr a.below, names,
    (image_check_iff_l e ei ef Y H d L _).mpr a.rank, internal_gname Y H e ei ef sub a.generic,
    (image_check_iff_l e ei ef Y H d S _).mpr a.table,
    (internal_bounded_force Y H e ei ef sub O O' descent_delta (descentEnv N v)
      (descent_names names) q hq ne).mpr a.force⟩

theorem collapse_descent (O : Cond_order_d M P R P)
    (O' : Cond_order_d D (e (j P)) (e (j R)) (e (j P))) (hp : M.mem p P) (ne : p ≠ P)
    (a : ForcedDescent D (e (j P)) (e (j R)) (e (j p)) (e (j b))
      (e (j X)) (e (j T)) (fun i => e (j (t i)))) :
    ForcedDescent M P R p b X T t := by
  exact elementary_descent Z Y j el (pull_descent Y H e ei ef sub
    (elementary_order Z Y j el O) O' ((elementary_mem el).mpr hp)
    (fun eq => ne (el.injective_l Z.1 Y.1 eq)) a)

end
end UltimateL.Seed
