import UltimateL_WoodinSteelSharpWadgeJoin
import UltimateL_WoodinSteelSharpTypeDescent
/-! A single true real code of the given source diagram lies below the
comparison generator, not just its separate internal finite slices.
The query relation is a fixed actual set of the native model and is
transported once, uniformly in the arity. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Intro.Wadge UltimateL.Sealing.Reduction

variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF)
variable (e : N.Domain → M.Domain) (ei : Function.Injective e)
  (ef : ∀ a y, M.mem y (e a) ↔ ∃ x, N.mem x a ∧ e x = y)
local_alias "kN" => ZF.modelsKP W
local_alias "kM" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kN
local_alias "K" => kp_pair_l kM
include ei ef

set_predicate MeasuredArityBit / measuredArityBit_m (G Δ n b) in M using K :=
  ⟪∃ j, rd_entry0_sat_l(b,j,G) ∧ j ∈ Δ ∧ mc_arity_sat_l(j,n)⟫

set_option maxHeartbeats 1500000 in
theorem measured_diagram_below_generator {w κ c X R B u ℝ G : N.Domain}
    {C' Q' S' P' T' J' A' F' H Δ δ g D : M.Domain}
    (hw : N.IsOmega w) (real : Baire_d K (e w) (e ℝ))
    (src : Smdl_d I c X R) (bx : N.MemberSubset B X) (ux : N.mem u X)
    (kx : N.MemberSubset κ X)
    (f' : Mc_family_d kM (e w) (e κ) (e c) (e X) (e B) (e u) C' Q' S' P' T' J' A' F')
    (bp : Bp_set_d K (e w) (e c) (e X) (e B) (e u) H J' Δ)
    (ind : Mc_indiscernible_d K (e w) (e c) (e X) (e B) (e u) H)
    (hk : M.MemberSubset H (e κ))
    (en : M.IsSetFunctionFromTo K g δ H) (inc : M.IsIncreasingOrdinalSequence K g δ)
    (long : M.MemberSubset (e w) δ) (cc : Cc_d K (e w) (e ℝ))
    (dominates : ∀ A, N.MemberSubset A ℝ → Reduces (M:=M) (e w) (e ℝ) (e A) D) :
    ∃ o Y, (∀ i, ¬ M.mem i o) ∧ M.MemberSubset Y (e ℝ) ∧
      (∀ n x b, M.mem n (e w) → M.mem x (e ℝ) → M.mem b (e ℝ) →
        Rd_entry_d o n x → Shift (M:=M) (e w) x b →
        (M.mem x Y ↔ MeasuredArityBit Z (e G) Δ n b)) ∧
      Reduces (M:=M) (e w) (e ℝ) Y D := by
  let ω := e w
  let RR := e ℝ
  let G' := e G
  obtainₛ PP, pow := ⟪𝒫(RR)⟫
  obtainₛ (point) F,rows,tab := ⟪n ∈ ω ↦ A ∈ PP | ∀ b, b ∈ A ↔
    b ∈ RR ∧ MeasuredArityBit(G',Δ,n,b)⟫ using K
  case value =>
    intro n _
    obtainₛ A, row := ⟪b ∈ RR | MeasuredArityBit(G',Δ,n,b)⟫ using K
    exact ⟨A,(pow A).mpr (fun x h => ((row x).mp h).1),row,
      fun T t => Z.1.eq_of_same_members _ _ (fun b => (row b).trans (t b).symm)⟩
  obtain ⟨o,zero,ow⟩ := real.1.1.1
  obtain ⟨Y,tag,low⟩ := countable_arity_join_reduces Z real zero ow cc rows (by
    intro n A nA
    have nw := rows.input_mem_of_pairMember nA
    obtain ⟨V,sub,row⟩ := measured_real_query_slice W Z e ei ef hw real.1 src bx ux kx f' bp ind hk en inc long nw (ℝ:=ℝ) (G:=G)
    have eq := Z.1.eq_of_same_members A (e V) (fun b => (((tab n A).mp nA).2 b).trans (row b).symm)
    exact eq.symm ▸ dominates V sub)
  refine ⟨o,Y,zero,fun x hx => ((tag x).mp hx).1,?_,low⟩
  intro n x b nw xr br xn shift
  obtain ⟨A,_,nA⟩ := rows.2.2 n nw
  have rb := ((tab n A).mp nA).2 b
  constructor
  · intro xy
    obtain ⟨_,n',_,b',br',A',xn',shift',nA',ba'⟩ := (tag x).mp xy
    obtain rfl := ((real.2 x).mp xr).1.2 o n n' xn xn'
    obtain rfl := shift_unique Z real br br' shift shift'
    obtain rfl := rows.1.2 n A A' nA nA'
    exact (rb.mp ba').2
  · intro bit
    exact (tag x).mpr ⟨xr,n,nw,b,br,A,xn,shift,nA,rb.mpr ⟨br,bit⟩⟩
#print axioms measured_diagram_below_generator
end UltimateL.Intro.RankMarker.SteelCaseTwo
