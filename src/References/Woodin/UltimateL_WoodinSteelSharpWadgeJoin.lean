import UltimateL_WoodinSteelSharpArityJoin
import UltimateL_SteelGraph
import YesMetaZFC.SetTheory.Descriptive.Projective.Strict

/-! Countable choice **only for reals** is enough to make the reductions
uniform. Each possible reduction is selected by its real closed-graph
code, never by choosing from an arbitrary family of sets of reals. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Intro.Wadge UltimateL.Sealing.Reduction
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

private set_predicate CodedReduction / codedReduction_m (w R bT U V E d code A D h) in M using Z.1 :=
  ⟪fn0_sat_l(R,R,h) ∧
    (∀ x ∈ R, ∀ y ∈ R, rd_entry0_sat_l(x,y,h) → ∀ i ∈ w, ∃ n ∈ w,
      ∀ u ∈ R, ∀ v ∈ R, rd_entry0_sat_l(u,v,h) → Initial(n,x,u) →
      ∀ a, rd_entry0_sat_l(i,a,y) → rd_entry0_sat_l(i,a,v)) ∧
    (∀ x ∈ R, ∀ y ∈ R, rd_entry0_sat_l(x,y,h) → (x ∈ A ↔ y ∈ D)) ∧
    (∀ x ∈ R, ∀ y ∈ R, Decodes(w,bT,U,V,E,d,code,x,y,y) ↔ rd_entry0_sat_l(x,y,h))⟫

set_option maxHeartbeats 2500000 in
theorem countable_arity_join_reduces {w R D F Q o : M.Domain}
    (real : Baire_d I w R) (zero : ∀ t, ¬ M.mem t o) (ow : M.mem o w)
    (cc : Cc_d I w R)
    (rows : M.IsSetFunctionFromTo I F w Q)
    (small : ∀ n A, Rd_entry_d (M:=M) n A F → Reduces (M:=M) w R A D) :
    ∃ Y, ArityJoin (M:=M) w R o F Y ∧ Reduces (M:=M) w R Y D := by
  obtain ⟨b,base⟩ := basis_exists Z real
  have eqw := base.reals.1.eq_l Z.1 real.1
  let T := b.T
  let U := b.U
  let V := b.V
  let E := b.E
  let d := b.d
  have fs : Fseq_space_d I w w T := eqw ▸ base.finite
  obtainₛ FS, space := ⟪R ⟶ R⟫ using I
  obtainₛ X, un := ⟪w ∪ R⟫
  letₛ C := ⟪n,c ∈ X | ∃ A, rd_entry0_sat_l(n,A,F) ∧ ∃ h ∈ FS,
    CodedReduction(w,R,T,U,V,E,d,c,A,D,h)⟫ using I with _rel, law
  obtain ⟨names, cf, useCode⟩ := cc C (by
    intro n nw
    obtain ⟨A,_,nA⟩ := rows.2.2 n nw
    obtain ⟨h,map,good⟩ := small n A nA
    obtain ⟨G,gc,graph⟩ := closed_graph Z real fs map
    obtain ⟨c,cr,bits⟩ := code_closed base gc
    have decode x (xr : M.mem x R) y (yr : M.mem y R) :
        Decodes (M:=M) w T U V E d c x y y ↔ Rd_entry_d x y h := by
      change Decodes (M:=M) w b.T b.U b.V b.E b.d c x y y ↔ _
      rw [← eqw]
      exact (bits x xr y yr y yr).trans (graph x xr y yr y yr)
    refine ⟨c,cr,(law n c).mpr ⟨(un n).mpr (.inl nw),(un c).mpr (.inr cr),
      A,nA,h,(space h).mpr (fn0_function_l K map.1),map.1,map.2,good,decode⟩⟩)
  obtainₛ (point) H, hf, spec := ⟪n ∈ w ↦ h ∈ FS | h ∈ FS ∧ ∃ A c, rd_entry0_sat_l(n,A,F) ∧
    rd_entry0_sat_l(n,c,names) ∧ CodedReduction(w,R,T,U,V,E,d,c,A,D,h)⟫ using I
  case total =>
    intro n nw
    obtain ⟨c,_,nc⟩ := cf.2.2 n nw
    obtain ⟨_,_,A,nA,h,sp,hg⟩ := (law n c).mp (useCode n c nc)
    exact ⟨h,sp,A,c,nA,nc,hg⟩
  case unique =>
    rintro n _ h v ⟨hS,A,c,_,nc,good⟩ ⟨vS,A',c',_,nc',good'⟩
    obtain rfl := cf.1.2 n c c' nc nc'
    have fh := (space h).mp hS
    have fv := (space v).mp vS
    apply fh.1.1.eq_of_pairMember_iff Z.1 fv.1.1
    intro x y
    constructor
    · intro xy
      have xr := fh.input_mem_of_pairMember xy
      have yr := fh.output_mem_of_pairMember xy
      exact (good'.2.2.2 x xr y yr).mp ((good.2.2.2 x xr y yr).mpr xy)
    · intro xy
      have xr := fv.input_mem_of_pairMember xy
      have yr := fv.output_mem_of_pairMember xy
      exact (good.2.2.2 x xr y yr).mp ((good'.2.2.2 x xr y yr).mpr xy)
  apply paste_arity_rows Z real zero ow rows hf
  intro n A h nA nh
  obtain ⟨_,_,A',c,nA',_,good⟩ := (spec n h).mp nh
  obtain rfl := rows.1.2 n A A' nA nA'
  exact ⟨⟨good.1,good.2.1⟩,good.2.2.1⟩
#print axioms countable_arity_join_reduces
end UltimateL.Intro.RankMarker.SteelCaseTwo
