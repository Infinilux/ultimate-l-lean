import UltimateL_Intro_GameClosed

/-!
# Determinacy implies the required Wadge comparison

The strategies are ordinary internal strategies of YesMetaZFC's AD.
The payoff and the two possible closed relations are actual sets of the
model. The alternatives only assert totality on the opponent's inputs.
-/

namespace UltimateL.Intro.Wadge
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}


variable {Z : M.Models ZF} {w R T L H J σ : M.Domain}
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_option maxHeartbeats 600000 in
theorem graph_exists (Z : M.Models ZF) (b : Bool) (w R L H J σ : M.Domain) :
    ∃ G, Graph Z b w R L H J σ G := by
  obtainₛ U,hu := ⟪R × R⟫ using I
  obtainₛ V,hv := ⟪R × U⟫ using I
  obtainₛ G,hg := ⟪p ∈ V | ∃ x ∈ R, ∃ q ∈ U, ∃ y ∈ R, ∃ z ∈ R,
    kpair0_sat_l(p,x,q) ∧ kpair0_sat_l(q,y,z) ∧
    (∃ r ∈ R, Play(L,H,J,R,r,x,y,z) ∧ Gm_follows_d[b] (w,σ,r))⟫ using I
  refine ⟨G,?_⟩
  intro x hx y hy z hz
  constructor
  · rintro ⟨q,eq,p,ep,hp⟩
    obtain ⟨_,x',_,q',_,y',_,z',_,ep',eq',h⟩ := (hg p).mp hp
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ep ep'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M eq eq'
    exact h
  · intro h
    obtain ⟨q,eq⟩ := I.total y z
    obtain ⟨p,ep⟩ := I.total x q
    have hq := (hu q).mpr ⟨y,hy,z,hz,eq⟩
    exact ⟨q,eq,p,ep,(hg p).mpr ⟨(hv p).mpr ⟨x,hx,q,hq,ep⟩,x,hx,q,hq,y,hy,z,hz,ep,eq,h⟩⟩


set_option maxHeartbeats 600000 in
theorem alternative_of_ad (Z : M.Models ZF) (reals : Baire_d I w R)
    (finite : Fseq_space_d I w w T) (ad : AD_d I) (B Q : M.Domain) :
    Alternative (M := M) R T B Q := by
  obtain ⟨L,H,turns⟩ := turns_exist Z reals.1
  obtain ⟨J,pair⟩ := npair_exists_l I Z reals.1
  have g : Game Z w R T L H J := ⟨reals,finite,turns,pair⟩
  obtainₛ P,pay := ⟪r ∈ R | ∃ x ∈ R, ∃ y ∈ R, ∃ z ∈ R,
    Play(L,H,J,R,r,x,y,z) ∧ (x ∈ B ↔ Rd_entry_d(y,z,Q))⟫ using I
  rcases (ad_iff_l I Z.1 reals finite).mp ad P (fun r hr => ((pay r).mp hr).1) with
    ⟨σ,fs,win⟩|⟨σ,fs,win⟩
  · obtain ⟨G,hg⟩ := graph_exists Z true w R L H J σ
    refine ⟨G,g.closed hg,.inl ⟨?_,?_⟩⟩
    · intro y hy z hz
      obtain ⟨x,hx,h⟩ := g.first fs hy hz
      exact ⟨x,hx,(hg x hx y hy z hz).mpr h⟩
    · intro x hx y hy z hz triple
      obtain ⟨r,hr,p,follow⟩ := (hg x hx y hy z hz).mp triple
      obtain ⟨_,x',_,y',hy',z',hz',p',payoff⟩ := (pay r).mp (win r hr follow)
      obtain ⟨rfl,rfl,rfl⟩ := g.unique hy hz hy' hz' p p'
      exact payoff
  · obtain ⟨G,hg⟩ := graph_exists Z false w R L H J σ
    refine ⟨G,g.closed hg,.inr ⟨?_,?_⟩⟩
    · intro x hx
      obtain ⟨y,hy,z,hz,h⟩ := g.second fs hx
      exact ⟨y,hy,z,hz,(hg x hx y hy z hz).mpr h⟩
    · intro x hx y hy z hz triple
      obtain ⟨r,hr,p,follow⟩ := (hg x hx y hy z hz).mp triple
      have lose : ¬ M.mem r P := win r hr follow
      have ne : ¬(M.mem x B ↔ Rd_entry_d y z Q) :=
        fun h => lose ((pay r).mpr ⟨hr,x,hx,y,hy,z,hz,p,h⟩)
      exact ⟨fun h k => ne ⟨fun _ => k,fun _ => h⟩,fun k =>
        Classical.byContradiction fun h => ne ⟨fun a => (h a).elim,fun a => (k a).elim⟩⟩

end UltimateL.Intro.Wadge
