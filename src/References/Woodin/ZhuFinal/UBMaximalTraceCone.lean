import UBMaximalTraceCapture
import UBStrongLocalCode
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2500000

/-- The original Turing cone can be met from each S-degree
above c without changing that degree: code the pair (x,c)
in the actual relative universe, using its own ZFC. -/
theorem vp_same_degree_base {w R o S c x U : M.Domain}
    (real : Baire_d J w R) (sord : ∀ q,M.mem q S → M.IsOrdinal q)
    (xr : M.mem x R) (cr : M.mem c R) (su : Seed (M:=M) S x U)
    (cx : RelLe (M:=M) S c x) :
    ∃ y,M.mem y R ∧ RelLe (M:=M) o c y ∧
      RelLe (M:=M) S x y ∧ RelLe (M:=M) S y x := by
  let W := relativeModel Z U
  let CW := ordinal_real_relative_zfc Z real.1 sord (fn0_of_function_l K ((real.2 x).mp xr)) su
  let V := ZFC.models_zf_l CW
  let I := kp_pair_l (ZF.modelsKP V)
  let e : FullMap W M := ⟨Subtype.val,(la_inner_l Z su.transitive).inj,(la_inner_l Z su.transitive).full⟩
  let w0 : W.Domain := ⟨w,la_ordinal_l U (ZF.models_kpi_l Z) su.transitive (real.1.isOrdinal K)⟩
  let x0 : W.Domain := ⟨x,su.contains_right Z⟩
  let c0 : W.Domain := ⟨c,(rel_le_seed Z su).mp cx⟩
  have ww := la_omega_l U Z su.transitive real.1
  have xf := (rq_fn_image_l V Z e.map e.inj e.full w0 w0 x0).mpr (fn0_of_function_l K ((real.2 x).mp xr))
  have cf := (rq_fn_image_l V Z e.map e.inj e.full w0 w0 c0).mpr (fn0_of_function_l K ((real.2 c).mp cr))
  obtain ⟨p,pp⟩ := I.total x0 c0
  obtain ⟨C,h,cover⟩ := hc_actual_pair CW ww (actual_real_hc_zf V ww xf) (actual_real_hc_zf V ww cf) pp
  obtain ⟨z,ze,zw⟩ := ww.1.1
  obtain ⟨f,g,idx⟩ := kc_index_exists_l V ww
  obtain ⟨b,D,F,bb,code⟩ := kc_object_encode_l V ww zw idx cover
  let y := b.val
  have yr : M.mem y R := (real.2 y).mpr (fn0_function_l K
    ((rq_fn_image_l V Z e.map e.inj e.full w0 w0 b).mp bb.1))
  obtain ⟨U₁,t₁⟩ := seed_exists Z o y
  obtain ⟨U₂,t₂⟩ := seed_exists Z S y
  have h₁ := relative_packet_unpack V Z e ww ze idx bb.1 code pp t₁
  have h₂ := relative_packet_unpack V Z e ww ze idx bb.1 code pp t₂
  exact ⟨y,yr,(rel_le_seed Z t₁).mpr h₁.2,(rel_le_seed Z t₂).mpr h₂.1,
    (rel_le_seed Z su).mpr b.property⟩

/-- Actual S-cone capture, in the canonical model L(S,d).
The witness a is the exact original trace A∩d. -/
theorem vp_degree_trace_capture {w R o S P c x d U A a : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (sord : ∀ q,M.mem q S → M.IsOrdinal q)
    (cone : ∀ y,M.mem y R → RelLe (M:=M) o c y → RelativeIncl (M:=M) R P S y)
    (xr : M.mem x R) (cr : M.mem c R) (cx : RelLe (M:=M) S c x)
    (deg : RelDegree R S x d) (factor : Seed (M:=M) S d U)
    (sub : M.MemberSubset A R)
    (φ : Formula 1 2) (closed : φ.FreeClosed)
    (pay : ∀ y,M.mem y R → (M.mem y A ↔ Formula.satisfies
      (⟨fun i=>[P,y].get i,fun _=>P⟩ : Env M 2) (vpPay_m φ)))
    (lawA : ∀ y,M.mem y a ↔ M.mem y A ∧ M.mem y d) :
    La_d U a := by
  obtain ⟨U₀,su⟩ := seed_exists Z S x
  obtain ⟨y,yr,cy,xy,yx⟩ := vp_same_degree_base Z real sord xr cr su cx
  obtain ⟨d',deg'⟩ := relative_degree Z R S y
  obtain rfl : d'=d := ((relative_degree_eq Z xr yr deg deg').mpr ⟨xy,yx⟩).symm
  obtain ⟨U',s'⟩ := seed_exists Z S y
  have h := vp_local_trace_capture Z real ad dc sord cone yr cy s' deg' sub φ closed pay lawA
  exact (relative_degree_factor Z real yr s' deg' factor a).mp h

/-- Maximality of one ordinal code supplies actual local capture
for every real subset, with one fixed base c per subset. -/
theorem vp_maximal_computes_all_traces {w R o S : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (sord : ∀ q,M.mem q S → M.IsOrdinal q)
    (inf : LocalInfinityClause Z R)
    (max : ∀ P,(∀ q,M.mem q P → M.IsOrdinal q) →
      ∃ c,M.mem c R ∧ ∀ y,M.mem y R → RelLe (M:=M) o c y → RelativeIncl (M:=M) R P S y) :
    ∀ A,M.MemberSubset A R → ∃ c,M.mem c R ∧
      ∀ x d U a,M.mem x R → RelLe (M:=M) S c x →
        RelDegree R S x d → Seed (M:=M) S d U →
        (∀ y,M.mem y a ↔ M.mem y A ∧ M.mem y d) → La_d U a := by
  intro A sub
  obtain ⟨P,po,φ,cl,pay⟩ := vp_actual_local_code Z inf sub
  obtain ⟨c,cr,cone⟩ := max P po
  exact ⟨c,cr,fun x d U a xr cx deg factor lawA=>
    vp_degree_trace_capture Z real ad dc sord cone xr cr cx deg factor sub φ cl pay lawA⟩

#print axioms vp_same_degree_base
#print axioms vp_degree_trace_capture
#print axioms vp_maximal_computes_all_traces
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
