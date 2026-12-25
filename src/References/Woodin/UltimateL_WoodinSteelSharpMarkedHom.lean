import UltimateL_WoodinSteelSharpDiagramCapture
import UltimateL_WoodinSteelSharpRealCatalog
/-! The actual all-arity marked blueprint has a definite real code below
the source higher generator. The native reader is constructed independently
of the blueprint, and every legal outer task is isolated by that reader. -/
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
set_option maxHeartbeats 1800000 in
theorem native_marked_blueprint_in_hom {w κ c X L R B u chart : N.Domain}
    {C' Q' S' P' T' J' A' F' H Δ δ g D : M.Domain} (Hom : M.Domain → Prop)
    (real₀ : Baire_d I w R) (real : Baire_d K (e w) (e R))
    (names : N.IsSetFunctionFromTo I chart R B) (onto : N.IsSetSurjectiveOnto I chart R B)
    (src : Smdl_d I c X L) (bx : N.MemberSubset B X) (ux : N.mem u X)
    (kx : N.MemberSubset κ X)
    (f' : Mc_family_d kM (e w) (e κ) (e c) (e X) (e B) (e u) C' Q' S' P' T' J' A' F')
    (bp : Bp_set_d K (e w) (e c) (e X) (e B) (e u) H J' Δ)
    (ind : Mc_indiscernible_d K (e w) (e c) (e X) (e B) (e u) H)
    (hk : M.MemberSubset H (e κ))
    (en : M.IsSetFunctionFromTo K g δ H) (inc : M.IsIncreasingOrdinalSequence K g δ)
    (long : M.MemberSubset (e w) δ) (cc : Cc_d K (e w) (e R))
    (inHom : Hom D)
    (closed : ∀ Y V, M.MemberSubset Y (e R) → Hom V → Reduces (M:=M) (e w) (e R) Y V → Hom Y)
    (dominates : ∀ A, N.MemberSubset A R → Reduces (M:=M) (e w) (e R) (e A) D) :
    ∃ (G : N.Domain) (o Y : M.Domain), (∀ i, ¬ M.mem i o) ∧ M.MemberSubset Y (e R) ∧ Hom Y ∧
      (∀ n x b, M.mem n (e w) → M.mem x (e R) → M.mem b (e R) → Rd_entry_d o n x →
        Shift (M:=M) (e w) x b → (M.mem x Y ↔ MeasuredArityBit Z (e G) Δ n b)) ∧
      ∀ j, M.mem j J' → ∃ n b x, M.mem n (e w) ∧ M.mem b (e R) ∧ M.mem x (e R) ∧
        Mc_arity_d K j n ∧ (∀ j', M.mem j' J' → (Rd_entry_d b j' (e G) ↔ j'=j)) ∧
        Rd_entry_d o n x ∧ Shift (M:=M) (e w) x b ∧ (M.mem x Y ↔ M.mem j Δ) := by
  obtain_dep ⟨C,Q,S,P,T,J,A,F,f⟩ := mc_family_exists_l W real₀.1 κ c X B u
  obtain ⟨G,_,codes⟩ := native_marked_query_catalog W real₀ names onto f
  have jj := marked_formula_pool_image W Z e ei ef real₀.1 real.1 f f'
  have em {a b} : M.mem (e a) (e b) ↔ N.mem a b := image_member_l e ei ef
  have ent := image_entry_iff_l e ei ef (KP.exists_pair kN) Z.1
  obtain ⟨o,Y,empty,sub,bits,low⟩ := measured_diagram_below_generator W Z e ei ef real₀.1 real
    src bx ux kx f' bp ind hk en inc long cc dominates (G:=G)
  refine ⟨G,o,Y,empty,sub,closed Y D sub inHom low,bits,?_⟩
  intro j jJ
  obtain ⟨i,ij,rfl⟩ := (ef J j).mp (jj.symm ▸ jJ)
  obtain ⟨b,br,code⟩ := codes i ij
  have rigid j' (jin : M.mem j' J') : Rd_entry_d (e b) j' (e G) ↔ j'=e i := by
    obtain ⟨v,_,rfl⟩ := (ef J j').mp (jj.symm ▸ jin)
    exact (ent b v G).symm.trans ((code v).trans ⟨congrArg e, fun h => ei h⟩)
  obtain ⟨v,vT,p,_,jp⟩ := (f'.domain (e i)).mp jJ
  obtain ⟨a,_,n,nw,ac⟩ := (f'.labels v).mp vT
  have ar : Mc_arity_d K (e i) n := ⟨a,p,v,ac,jp⟩
  obtain ⟨x,xr,xn,shift⟩ := prepend_real Z real empty nw (em.mpr br)
  refine ⟨n,e b,x,nw,em.mpr br,xr,ar,rigid,xn,shift,(bits n x (e b) nw xr (em.mpr br) xn shift).trans ?_⟩
  constructor
  · rintro ⟨j,edge,mem,_⟩
    exact (rigid j ((bp j).mp mem).1).mp edge ▸ mem
  · exact fun h => ⟨e i,(rigid (e i) jJ).mpr rfl,h,ar⟩
#print axioms native_marked_blueprint_in_hom
end UltimateL.Intro.RankMarker.SteelCaseTwo
