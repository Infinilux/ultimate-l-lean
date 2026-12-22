import UltimateL_Intro_GameAlternative

/-!
# Moving Wadge comparisons to an outer model

Only the closed relation (and its basic neighbourhoods) need be moved.
The outer model need not satisfy any determinacy assumption.
-/

namespace UltimateL.Intro.Wadge
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}


variable (Z : M.Models ZF) (ZN : N.Models ZF)
    {e : N.Domain → M.Domain} (inner : Im_d e)
    {r t g x y z a q : N.Domain} {w T : M.Domain}

include Z ZN inner

theorem triple_image :
    Triple (M := N) g x y z ↔ Triple (M := M) (e g) (e x) (e y) (e z) := by
  obtain ⟨p,hp⟩ := (kp_pair_l (ZF.modelsKP ZN)).total y z
  have edge := image_entry_iff_l e inner.inj inner.full (KP.exists_pair (ZF.modelsKP ZN)) Z.1
  constructor
  · rintro ⟨u,hu,entry⟩
    exact ⟨e u,image_kpair_l e inner.full hu,(edge _ _ _).mp entry⟩
  · rintro ⟨u,hu,entry⟩
    obtain rfl := kpair_unique_l M Z.1 hu (image_kpair_l e inner.full hp)
    exact ⟨p,hp,(edge _ _ _).mpr entry⟩

theorem Closed.map (cl : Closed (M := N) r t g) :
    Closed (M := M) (e r) (e t) (e g) := by
  intro a ha b hb c hc miss
  obtain ⟨x,hx,rfl⟩ := (inner.full r a).mp ha
  obtain ⟨y,hy,rfl⟩ := (inner.full r b).mp hb
  obtain ⟨z,hz,rfl⟩ := (inner.full r c).mp hc
  obtain ⟨s,hs,u,hu,v,hv,sx,uy,vz,box⟩ :=
    cl x hx y hy z hz (fun h => miss ((triple_image Z ZN inner).mp h))
  have mem {x} (h : N.mem x t) := (image_member_l e inner.inj inner.full).mpr h
  have sub {x y} := image_subset_iff_l e inner.inj inner.full (a := x) (b := y)
  refine ⟨e s,mem hs,e u,mem hu,e v,mem hv,sub.mpr sx,sub.mpr uy,sub.mpr vz,?_⟩
  intro a ha b hb c hc sa ub vc tri
  obtain ⟨x,hx,rfl⟩ := (inner.full r a).mp ha
  obtain ⟨y,hy,rfl⟩ := (inner.full r b).mp hb
  obtain ⟨z,hz,rfl⟩ := (inner.full r c).mp hc
  exact box x hx y hy z hz (sub.mp sa) (sub.mp ub) (sub.mp vc)
    ((triple_image Z ZN inner).mpr tri)

theorem Alternative.map (alt : Alternative (M := N) r t a q) :
    Alternative (M := M) (e r) (e t) (e a) (e q) := by
  have mem {x} (h : N.mem x r) := (image_member_l e inner.inj inner.full).mpr h
  have edge y z := image_entry_iff_l e inner.inj inner.full (KP.exists_pair (ZF.modelsKP ZN)) Z.1 y z q
  obtain ⟨g,cl,⟨tot,win⟩|⟨tot,win⟩⟩ := alt
  · refine ⟨e g,cl.map Z ZN inner,.inl ⟨?_,?_⟩⟩
    · intro y hy z hz
      obtain ⟨y',hy',rfl⟩ := (inner.full r y).mp hy
      obtain ⟨z',hz',rfl⟩ := (inner.full r z).mp hz
      obtain ⟨x,hx,h⟩ := tot y' hy' z' hz'
      exact ⟨e x,mem hx,(triple_image Z ZN inner).mp h⟩
    · intro x hx y hy z hz h
      obtain ⟨x',hx',rfl⟩ := (inner.full r x).mp hx
      obtain ⟨y',hy',rfl⟩ := (inner.full r y).mp hy
      obtain ⟨z',hz',rfl⟩ := (inner.full r z).mp hz
      have won := win x' hx' y' hy' z' hz' ((triple_image Z ZN inner).mpr h)
      exact (image_member_l e inner.inj inner.full).trans (won.trans (edge y' z'))
  · refine ⟨e g,cl.map Z ZN inner,.inr ⟨?_,?_⟩⟩
    · intro x hx
      obtain ⟨x',hx',rfl⟩ := (inner.full r x).mp hx
      obtain ⟨y,hy,z,hz,h⟩ := tot x' hx'
      exact ⟨e y,mem hy,e z,mem hz,(triple_image Z ZN inner).mp h⟩
    · intro x hx y hy z hz h
      obtain ⟨x',hx',rfl⟩ := (inner.full r x).mp hx
      obtain ⟨y',hy',rfl⟩ := (inner.full r y).mp hy
      obtain ⟨z',hz',rfl⟩ := (inner.full r z).mp hz
      have won := win x' hx' y' hy' z' hz' ((triple_image Z ZN inner).mpr h)
      exact (image_member_l e inner.inj inner.full).trans (won.trans (not_congr (edge y' z')))

theorem alternative_of_inner_ad (reals : Baire_d (kp_pair_l (ZF.modelsKP Z)) w (e r))
    (finite : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) w w T)
    (ad : AD_d (kp_pair_l (ZF.modelsKP ZN))) (a q : N.Domain) :
    Alternative (M := M) (e r) T (e a) (e q) := by
  obtain ⟨v,hv⟩ := reflect_reals Z ZN inner reals
  obtain ⟨b,hb⟩ := basis_exists ZN hv
  have h := hb.map Z ZN inner reals
  have eq := h.reals.1.eq_l Z.1 reals.1
  obtain rfl := eq
  obtain rfl := Z.1.eq_of_same_members T (e b.T) fun s => (finite s).trans (h.finite s).symm
  exact (alternative_of_ad ZN hb.reals hb.finite ad a q).map Z ZN inner

end UltimateL.Intro.Wadge

namespace UltimateL.Intro
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive LargeCardinal
open UltimateL.Sealing

/-- A common AD model for each pair of universally Baire parameters,
not an assertion of determinacy in L(Γ,ℝ) or in V. -/
def WoodinPairAD : Prop :=
  ∀ (M : Structure.{0}) (C : M.Models ZFC), (∃ e : Nat → M.Domain, Function.Surjective e) →
    Wd_proper_d (pairs C) → ∀ {w R Γ A B : M.Domain}, Baire_d (pairs C) w R →
      TopGamma (M := M) w R Γ → M.mem A Γ → M.mem B Γ →
        ∃ E U, Seed (M := M) E R U ∧ La_d U A ∧ La_d U B ∧
          (relativeModel (ZFC.models_zf_l C) U).SatisfiesSentence Axioms.ad_axiom

theorem WoodinPairAD.wadge (pair : WoodinPairAD) : WoodinWadge := by
  intro M C cnt pc w R Γ F reals good finite A B S ha hb s Q hQ
  let Z := ZFC.models_zf_l C
  obtain ⟨E,U,u,au,bu,ad⟩ := pair M C cnt pc reals good ha hb
  have W := la_model_zf_l U Z u.transitive
  let b : (relativeModel Z U).Domain := ⟨B,bu⟩
  let q : (relativeModel Z U).Domain := ⟨Q,Wadge.subsets Z s u au Q hQ⟩
  exact Wadge.alternative_of_inner_ad Z W (la_inner_l Z u.transitive)
    (r := u.real Z) reals finite ((ad_axiom_sat_l (ZF.modelsKP W)).mp ad) b q

end UltimateL.Intro
