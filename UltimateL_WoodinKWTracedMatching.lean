import UltimateL_WoodinKWMatched
import UltimateL_WoodinKWTracedPoints

/-!
From a traced UB seed to one exterior, its concrete HOD, one full Levy
generic there and the actual standard bounded-stage R*. This does not
identify a Hom* family, put a sequence of Woodins below the height,
or transfer arbitrary exterior sets of reals back to the seed.
-/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 3900000

def GhKWTracedMatching {w R A Y D U S E P O : M.Domain} {G : M.Domain → Prop}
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

        GhKWSmallPowers W (j.map w) (j.map Ω) ∧
        GhKWMatched W (hb_model_zfc_l W p) (ghKWHODMap W p) (j.map Ω) (j.map R)

theorem gh_kw_traced_matching {V : Structure.{0}} (C : V.Models ZFC)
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
        GhKWTracedMatching W ext := by
  intro D N W r a
  obtain ⟨v,θ,τ,Y,T,Dg,U,F,E,P,O,nr,th,low,o,ys,dec,seedY,all,ne,force⟩ :=
    gh_kw_traced_points C count pc tr real sub ub seed
  obtain ⟨ad,_,v₀,_,nr₀,_,dc,_⟩ := gh_traced_local_ad_plus_checked V C count pc tr real sub ub seed
  have eq : v₀=v := nr₀.1.eq_l W.1 nr.1
  rw [eq] at dc
  obtain ⟨s,_,onto⟩ := gh_kw_enum (fun x : N.Domain => x.val) (fun _ _ h => Subtype.ext h)
    count (fun _ => True) ⟨r,trivial⟩
  refine ⟨v,θ,τ,Y,T,Dg,U,F,E,P,O,nr,th,low,o,ys,dec,seedY,all,ne,fun b bp => ?_⟩
  obtain ⟨G,bg,ext,j,im,old,upper,ground,t,p,Γ,ft,path,tail,pair,ac,hy,core,cover,fixed,replay,
    Ω,one,points⟩ := force b bp
  let L := extension_l N W P O P G
  let W₁ := preserves_zf_l ext.frame.preorder W ext.generic
  have small := gh_kw_small_powers W ext.frame ext.cc ext.generic j old nr ad dc upper one
  have birth y (yr : L.mem y (j.map r)) :
      GhKWCollapseBirth (hb_model_zfc_l W₁ p) (ghKWHODMap W₁ p) (j.map Ω) y := by
    obtain ⟨n,nw,gate⟩ := points y yr
    obtain ⟨d,X,rd,sample,yx,_,_,od,alg⟩ := gate n nw (KP.mem_irrefl_d (ZF.modelsKP W) n)
    exact gh_kw_collapse_birth W₁ small od alg yx ((upper.2 y).mp yr)
  let δ : (hb_model_l W₁ p).Domain := ⟨j.map Ω,ha_ordinal_l W₁ false p small.one.1⟩
  have cnt : ∃ f : Nat → L.Domain, Function.Surjective f :=
    extension_countable_l W (B:=P) (R:=O) (z:=P) (G:=G) s (fun x => onto x trivial)
  refine ⟨G,bg,ext,j,im,old,upper,ground,t,p,Γ,ft,path,tail,pair,ac,hy,core,cover,fixed,replay,
    Ω,one,small,?_⟩
  exact gh_kw_matched W₁ (hb_model_zfc_l W₁ p) (ghKWHODMap W₁ p) small upper birth (δ:=δ) rfl cnt

#print axioms gh_kw_traced_matching
end UltimateL.Intro.RankMarker
