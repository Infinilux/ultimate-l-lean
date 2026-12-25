import UltimateL_WoodinKWOriginalClass
import UltimateL_WoodinKWPathReals
import UltimateL_WoodinGHKWPrikryTrace

/-! The old pointclass embeds into the exterior HOD core for the actual
generic path, not a free choice of auxiliary model. The inclusion proved
here is only forward. No Woodin sequence, Levy alignment, reverse
inclusion, or bounded-tree representation is asserted. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 3900000

def GhKWTracedCore {w R A Y D U S E P O : M.Domain} {G : M.Domain → Prop}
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
      GhKWCoreReplay W j A R Γ

theorem gh_kw_exterior_core {w R A Y D U S E P O T L τ : M.Domain} {G : M.Domain → Prop}
    (ext : GhKWExterior Z w R A Y D U S E P O G)
    (real : Baire_d J w R) (ar : M.MemberSubset A R)
    (a : Seed (M:=M) A R L) (gen : ∀ z, La_d L z)
    (o : M.IsOrdinal τ) (ys : M.MemberSubset Y τ)
    (y : Seed (M:=M) Y R T) (all : ∀ z, La_d T z)
    (each : ∀ B S, M.MemberSubset B R → Seed (M:=M) B R S →
      (relativeModel Z S).SatisfiesSentence ghKWClassSentence) :
    GhKWTracedCore Z ext := by
  let V := extension_l M Z P O P G
  let W := preserves_zf_l ext.frame.preorder Z ext.generic
  obtain ⟨j,old,ord,br,_,_,ground⟩ := ext.ground
  have im : Im_d j.map := ⟨j.inj,j.full,fun b bo => by
    obtain ⟨v,_,hv⟩ := (ord b).mp bo
    exact ⟨v,hv⟩⟩
  obtain ⟨t,tf,read⟩ := gh_kw_path_value_set Z ext.frame ext.generic j old
  obtain ⟨p,Γ,pair,ac,hy,core,cover⟩ :=
    gh_kw_core_includes W Z j im ghKWClassSentence o ys y all each t
  refine ⟨j,im,old,br,ground,t,p,Γ,tf,read,?_,pair,ac,hy,core,cover,?_,
    gh_kw_core_replay W Z j im ar a gen cover⟩
  · intro b rb
    obtain ⟨n,nw,after⟩ := gh_kw_path_reals Z ext.frame ext.generic real ext.degrees ext.cones rb
    exact ⟨n,nw,fun i d hit => after i d ((read i d).mp hit)⟩
  · intro B _ x f g
    unfold GhFixedGoal
    rw [rt_truth_of_full_real_set j]
    have eq : j.map ∘ (fun i : Fin 3 => [x,f,g].get i) =
        (fun i => [j.map x,j.map f,j.map g].get i) :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
    rw [eq]
    exact Iff.rfl

/-- In the actual principal trace, construct the forcing, generic,
exterior HOD parameter, pointclass and both of the original-test copies.
A successful old E itself belongs to the constructed pointclass. -/
theorem gh_kw_traced_core {V : Structure.{0}} (C : V.Models ZFC)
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
        GhKWTracedCore W ext := by
  intro D N W r a
  obtain ⟨v,θ,τ,Y,T,Dg,U,F,E,P,O,nr,th,low,o,ys,_,read,y,all,ne,force⟩ :=
    gh_kw_traced_exterior C count pc tr real sub ub seed
  obtain ⟨L,l⟩ := seed_exists W a r
  have gen : ∀ z : N.Domain, La_d L z := by
    have eq : L.val=S := (l.image D W (la_inner_l D seed.transitive)).unique D seed
    have same : L=(⟨S,la_seed_l S (ZF.models_kpi_l D)⟩ : N.Domain) := Subtype.ext eq
    rw [same]
    exact la_model_all_l D seed.transitive
  have ar : N.MemberSubset a r := fun x m => sub x.val m
  have each := gh_kw_original_class V C count pc tr real sub ub seed
  refine ⟨v,θ,τ,Y,T,Dg,U,F,E,P,O,nr,th,low,o,ys,read,y,all,ne,fun p pp => ?_⟩
  obtain ⟨G,hit,ext⟩ := force p pp
  exact ⟨G,hit,ext,gh_kw_exterior_core W ext nr ar l gen o ys y all each⟩

#print axioms gh_kw_exterior_core
#print axioms gh_kw_traced_core
end UltimateL.Intro.RankMarker
