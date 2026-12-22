import YesMetaZFC.Model.Forcing.Ground.CheckPool
import YesMetaZFC.Model.Forcing.Iteration.Names.Generic
import UltimateL_PrelimChartCode
namespace UltimateL.Prelim
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
universe u v w
variable {E : Structure.{u}} {M : Structure.{u}} {N : Structure.{v}} {D : Structure.{w}}

/-- A single condition fixes, in order, the source rank, generic set,
comparison table, selected graph, representatives, quotient carrier,
quotient, transitive target, collapse map and parameter name.
No condition is asked to force well-foundedness of a proper class. -/
structure ForcedChart (M : Structure) (P R z p b X T f : M.Domain)
    (t : Fin 10 → M.Domain) : Prop where
  base : M.mem b P
  below : Entry_d M p b R
  names : ∀ i, Name_d M P (t i)
  rank : Check_d M b X (t 0)
  generic : Gname_d P b (t 1)
  table : Check_d M b T (t 2)
  graph : Check_d M b f (t 3)
  force : Forces_d M P R z chartCode (chartEnv M t) p

variable (Z : M.Models ZF) {P R z p b X T f : M.Domain}
  (O : Cond_order_d M P R z) {J : M.Domain → Prop}
  (gen : Generic_d M P R z J)
  {t : Fin 10 → M.Domain}

theorem chart_names (h : ∀ i, Name_d M P (t i)) (v : Term 10) :
    Name_d M P (v.eval (chartEnv M t)) := by
  cases v with
  | bound i => exact h i
  | free _ => exact h 0

include Z O in
theorem ForcedChart.strengthen (h : ForcedChart M P R z p b X T f t)
    (hp : M.mem p P) {q} (hq : M.mem q P) (ne : q ≠ z) (qp : Entry_d M q p R) :
    ForcedChart M P R z q b X T f t := by
  apply ForcedChart.mk h.base (O.trans q p b hq hp h.base qp h.below) h.names h.rank
    h.generic h.table h.graph
  exact (forces_regular_l O Z chartCode _ (chart_names h.names)).1 p q hp
    ⟨hq,ne,qp⟩ h.force

variable (en : M.Domain → (extension_l M Z P R z J).Domain)
    (ground : ∀ x, Gval_d M P R z J x (en x))
    {H A C q U k a : (extension_l M Z P R z J).Domain}

include Z O gen en ground in
theorem generic_checks (hb : J b) (x s : M.Domain) (c : Check_d M b x s) :
    Qval_d M P R z J s (en x) := by
  obtain ⟨i,checks,_,_⟩ := check_map_l O Z gen hb
  rw [← (gval_check_map_l O Z gen hb i checks x (en x)).mp (ground x)]
  exact checks x s c

include Z O gen en ground in
theorem original_chart (hH : ∀ y, (extension_l M Z P R z J).mem y H ↔ ∃ p, J p ∧ en p = y)
    (hb : J b) (hc : Chart (en X) H (en T) (en f) A C q U k a) :
    ∃ p, ∃ t : Fin 10 → M.Domain, J p ∧ ForcedChart M P R z p b X T f t ∧
      Qval_d M P R z J (t 9) a := by
  have bp := (gen.proper b hb).1
  obtain ⟨x₀,c₀,_,_⟩ := zf_check_l M Z bp X
  obtain ⟨x₁,c₁⟩ := gname_exists_l Z bp
  obtain ⟨x₂,c₂,_,_⟩ := zf_check_l M Z bp T
  obtain ⟨x₃,c₃,_,_⟩ := zf_check_l M Z bp f
  obtain ⟨x₄,_,v₄⟩ := value_name_l A
  obtain ⟨x₅,_,v₅⟩ := value_name_l C
  obtain ⟨x₆,_,v₆⟩ := value_name_l q
  obtain ⟨x₇,_,v₇⟩ := value_name_l U
  obtain ⟨x₈,_,v₈⟩ := value_name_l k
  obtain ⟨x₉,_,v₉⟩ := value_name_l a
  have ck := generic_checks Z O gen en ground hb
  have ex := extension_ext_l O Z gen
  have v₁ : Qval_d M P R z J x₁ H := by
    obtain ⟨H',v⟩ := name_value_l (R:=R) (z:=z) (U:=J) c₁.1
    have eq := ex.eq_of_same_members H H' (fun y =>
      (hH y).trans (gname_value_l Z O gen c₁ v en ck y).symm)
    exact eq.symm ▸ v
  let names := chartArgs M x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉
  let vals := chartArgs (extension_l M Z P R z J) (en X) H (en T) (en f) A C q U k a
  have val : ∀ i, Qval_d M P R z J (names i) (vals i) :=
    chartArg_lift (M:=M) (N:=(extension_l M Z P R z J)) (r:=Qval_d M P R z J)
      (ck X x₀ c₀) v₁ (ck T x₂ c₂) (ck f x₃ c₃) v₄ v₅ v₆ v₇ v₈ v₉
  have named : ∀ i, Name_d M P (names i) := fun i => qval_name_l (val i)
  obtain ⟨p,hp,forced⟩ := (forcing_closed_truth_l Z O gen chartCode chartCode_closed
    (chartEnv M names) (chartEnv (extension_l M Z P R z J) vals) val).mpr ((chartCode_sat ex vals).mpr hc)
  obtain ⟨r,hr,rp,rb⟩ := gen.directed p b hp hb
  refine ⟨r,names,hr,⟨bp,rb,named,c₀,c₁,c₂,c₃,?_⟩,v₉⟩
  exact (forces_regular_l O Z chartCode _ (chart_names named)).1 p r
    (gen.proper p hp).1 ⟨(gen.proper r hr).1,(gen.proper r hr).2,rp⟩ forced

local notation "Ext" => extension_l M Z P R z J

include Z O gen en ground in
/-- Evaluate the certificate in *another* generic extension containing p.
No name is selected again at the lower model. -/
theorem ForcedChart.read (h : ForcedChart M P R z p b X T f t) (hp : J p) :
    ∃ H A C q U k a : (Ext).Domain,
      (∀ y, (Ext).mem y H ↔ ∃ r, J r ∧ en r = y) ∧
      Chart (en X) H (en T) (en f) A C q U k a ∧ Qval_d M P R z J (t 9) a := by
  have hb := gen.upward p b hp h.base h.below
  have ck := generic_checks Z O gen en ground hb
  have vals : ∀ i, ∃ x : (Ext).Domain, Qval_d M P R z J (t i) x :=
    fun i => name_value_l (h.names i)
  let v := fun i => Classical.choose (vals i)
  have vv : ∀ i, Qval_d M P R z J (t i) (v i) := fun i => Classical.choose_spec (vals i)
  have sat := (forcing_closed_truth_l Z O gen chartCode chartCode_closed
    (chartEnv M t) (chartEnv Ext v) vv).mp ⟨p,hp,h.force⟩
  have hc := (chartCode_sat (extension_ext_l O Z gen) v).mp sat
  rw [qval_unique_l (vv 0) (ck X _ h.rank), qval_unique_l (vv 2) (ck T _ h.table),
    qval_unique_l (vv 3) (ck f _ h.graph)] at hc
  exact ⟨v 1,v 4,v 5,v 6,v 7,v 8,v 9,gname_value_l Z O gen h.generic (vv 1) en ck,hc,vv 9⟩

end UltimateL.Prelim
