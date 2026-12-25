import UltimateL_WoodinKWTracedCore
import UltimateL_WoodinKWPathAlgebras

/-! The principal trace provides a single path, HOD parameter and
lower core. In that same HOD, on the very same path, every exterior
real belongs eventually to samples equipped with small point-generic
algebras.  This is not yet a simultaneous Levy generic. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 3900000

def GhKWTracedPoints {w R A Y D U S E P O : M.Domain} {G : M.Domain → Prop}
    (ext : GhKWExterior Z w R A Y D U S E P O G) : Prop :=
  let V := extension_l M Z P O P G
  let W := preserves_zf_l ext.frame.preorder Z ext.generic
  ∃ j : FullMap M V, Im_d j.map ∧ (∀ a, Gval_d M P O P G a (j.map a)) ∧
    Baire_d (kp_pair_l (ZF.modelsKP W)) (j.map w) (j.map R) ∧
    (∀ z, GhKWGround W (j.map Y) z ↔ ∃ a, j.map a=z) ∧
    ∃ t p Γ : V.Domain,
      Fn0_d (j.map w) (j.map D) t ∧
      (∀ i d, Rd_entry_d (j.map i) (j.map d) t ↔ GhKWPathRow (M:=M) G i d) ∧
      (∀ a, M.mem a R → ∃ n, M.mem n w ∧ ∀ i d, Rd_entry_d (j.map i) (j.map d) t →
        ¬ M.mem i n → (∃ x, M.mem x d) ∧ ∀ x, M.mem x d →
          ∀ q, KPair_d M q Y x → Hb_d q a) ∧
      KPair_d V p (j.map Y) t ∧ (hb_model_l W p).Models ZFC ∧ Hb_d p (j.map Y) ∧
      GhKWSymmetricCore (M:=V) ghKWClassSentence p (j.map R) Γ ∧
      (∀ B, M.MemberSubset B R → V.mem (j.map B) Γ) ∧
      (∀ B, M.MemberSubset B R → ∀ x f g, GhFixedGoal (M:=M) x f g B R ↔
        GhFixedGoal (M:=V) (j.map x) (j.map f) (j.map g) (j.map B) (j.map R)) ∧
      GhKWCoreReplay W j A R Γ ∧
      ∃ Ω : M.Domain, M.IsHartogsNumber J Ω w ∧
        ∀ y, V.mem y (j.map R) → ∃ n, M.mem n w ∧ ∀ i, M.mem i w → ¬ M.mem i n →
          ∃ d X, Rd_entry_d (j.map i) (j.map d) t ∧ GhKWSample (M:=M) Y R d X ∧
            V.mem y (j.map X) ∧ M.MemberSubset X R ∧ M.CardinalLessOrEqual J X w ∧
            Ob_d p (j.map X) ∧ GhKWPointAlgebra W (j.map w) p (j.map X) (j.map Ω)

theorem gh_kw_traced_points {V : Structure.{0}} (C : V.Models ZFC)
    (count : ∃ f : Nat → V.Domain, Function.Surjective f)
    (pc : Wd_proper_d (pairs C)) (tr : V.SatisfiesSentence traceSentence)
    {w R A S : V.Domain} (real : Baire_d (pairs C) w R) (sub : V.MemberSubset A R)
    (ub : UniversalBaire (M:=V) w R A) (seed : Seed (M:=V) A R S) :
    let D := ZFC.models_zf_l C
    let N := relativeModel D S
    let W := la_model_zf_l S D seed.transitive
    let r := seed.real D
    let a : N.Domain := ⟨A,seed.contains_left D⟩
    ∃ v θ τ Y T Dg U F E P O : N.Domain,
      Baire_d (kp_pair_l (ZF.modelsKP W)) v r ∧ Theta (kp_pair_l (ZF.modelsKP W)) r θ ∧
      N.mem τ θ ∧ N.IsOrdinal τ ∧ N.MemberSubset Y τ ∧ GhKWDecoded Y r a ∧
      Seed (M:=N) Y r T ∧ (∀ z, La_d T z) ∧ (∃ p,N.mem p P) ∧
      ∀ p, N.mem p P → ∃ G, G p ∧ ∃ ext : GhKWExterior W v r a Y Dg U F E P O G,
        GhKWTracedPoints W ext := by
  intro D N W r a
  obtain ⟨v,θ,τ,Y,T,Dg,U,F,E,P,O,nr,th,low,o,ys,dec,seedY,all,ne,force⟩ :=
    gh_kw_traced_core C count pc tr real sub ub seed
  obtain ⟨ad,_,v₀,_,nr₀,_,dc,_⟩ := gh_traced_local_ad_plus_checked V C count pc tr real sub ub seed
  have eq : v₀=v := nr₀.1.eq_l W.1 nr.1
  rw [eq] at dc
  obtain ⟨Ω,one⟩ := ZF.exists_hartogsNumber W (kp_pair_l (ZF.modelsKP W)) v
  refine ⟨v,θ,τ,Y,T,Dg,U,F,E,P,O,nr,th,low,o,ys,dec,seedY,all,ne,fun b bp => ?_⟩
  obtain ⟨G,bg,ext,j,im,old,upper,ground,t,p,Γ,ft,path,tail,pair,ac,hy,core,cover,fixed,replay⟩ :=
    force b bp
  refine ⟨G,bg,ext,j,im,old,upper,ground,t,p,Γ,ft,path,tail,pair,ac,hy,core,cover,fixed,replay,
    Ω,one,fun y yr => ?_⟩
  obtain ⟨x,xr,rfl⟩ := (j.full r y).mp yr
  obtain ⟨n,nw,gate⟩ := gh_kw_path_algebras W ext.frame ext.cc ext.generic j old im nr ad dc
    upper one ext.degrees ext.cones seedY all pair ft path xr
  refine ⟨n,nw,fun i iw ni => ?_⟩
  obtain ⟨d,X,rd,sample,xX,subX,small,od,alg⟩ := gate i iw ni
  exact ⟨d,X,rd,sample,j.mem.mpr xX,subX,small,od,alg⟩

#print axioms gh_kw_traced_points
end UltimateL.Intro.RankMarker
