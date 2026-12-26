import UBDerivedCanonicalRStarOrd
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing InnerModel.Relative
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M Y X : Structure.{0}} (Z : M.Models ZF) (ZY : Y.Models ZF) (ZX : X.Models ZF)
set_option maxHeartbeats 2500000

include ZX in
theorem vp_seed_unique {S R U V : X.Domain} (u : Seed (M:=X) S R U) (v : Seed (M:=X) S R V) : U=V := by
  obtain ⟨p,pp,pt⟩ := u
  obtain ⟨q,qp,qt⟩ := v
  have eq : p=q := ZX.1.eq_of_same_members p q fun a=>(pp a).trans (qp a).symm
  subst q
  exact tc_unique_l ZX.1 pt qt

include Z ZY ZX in
/-- Two actual full maps with all ordinals and the same two literal
seeds identify the original N=L(S,R) exactly with the relative
Jensen class of the full product extension. No comparison of
external well-founded models, no vague class OD absoluteness. -/
theorem vp_relative_ground_recover (e : FullMap M X) (r : FullMap Y X)
    {S R U : M.Domain} {S' R' : Y.Domain}
    (eo : ∀ a,X.IsOrdinal a→∃ i,e.map i=a) (ro : ∀ a,X.IsOrdinal a→∃ i,r.map i=a)
    (seed : Seed (M:=M) S R U) (all : ∀ a,La_d U a)
    (se : r.map S'=e.map S) (re : r.map R'=e.map R) :
    ∃ U',Seed (M:=Y) S' R' U'∧r.map U'=e.map U∧
      ∃ j : FullMap M (relativeModel ZY U'),Function.Surjective j.map∧∀ a,r.map (j.map a).val=e.map a := by
  obtain ⟨U',seed'⟩ := seed_exists ZY S' R'
  have seedX := vp_seed_image ZX Z e seed
  have seedX' := vp_seed_image ZX ZY r seed'
  have ue : r.map U'=e.map U := vp_seed_unique ZX (se ▸ re ▸ seedX') seedX
  have fwd a : ∃ b,La_d U' b∧r.map b=e.map a := by
    have laX := (vp_la_image_iff ZX Z e eo).mp (all a)
    obtain ⟨b,eq⟩ := la_full_image_contains ZY ZX r ro (ue.symm ▸ laX)
    exact ⟨b,(vp_la_image_iff ZX ZY r ro).mpr (eq.symm ▸ ue.symm ▸ laX),eq⟩
  have rev b (lb : La_d U' b) : ∃ a,r.map b=e.map a := by
    have laX := (vp_la_image_iff ZX ZY r ro).mp lb
    obtain ⟨a,eq⟩ := la_full_image_contains Z ZX e eo (ue ▸ laX)
    exact ⟨a,eq.symm⟩
  let j₀ : M.Domain→(relativeModel ZY U').Domain := fun a=>⟨(fwd a).choose,(fwd a).choose_spec.1⟩
  have align a : r.map (j₀ a).val=e.map a := (fwd a).choose_spec.2
  have ji : Function.Injective j₀ := fun a b eq=>e.inj ((align a).symm.trans ((congrArg (fun x=>r.map x.val) eq).trans (align b)))
  have onto : Function.Surjective j₀ := fun b=>by
    obtain ⟨a,eq⟩ := rev b.val b.property
    exact ⟨a,Subtype.ext (r.inj ((align a).trans eq.symm))⟩
  let j : FullMap M (relativeModel ZY U') := ⟨j₀,ji,by
    intro a b
    constructor
    · intro h
      obtain ⟨c,ca,ec⟩ := (e.full a (r.map b.val)).mp ((align a) ▸ r.mem.mpr h)
      exact ⟨c,ca,Subtype.ext (r.inj ((align c).trans ec))⟩
    · rintro ⟨c,ca,rfl⟩
      exact r.mem.mp ((align a).symm ▸ (align c).symm ▸ e.mem.mpr ca)⟩
  exact ⟨U',seed',ue,j,onto,align⟩

#print axioms vp_relative_ground_recover
end UltimateL.HODSeat.RelativeDegree.Vopenka
