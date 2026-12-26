import UltimateL_WoodinGHLimitOD
import UltimateL_WoodinCodedHelpers

/-! Transport the selected carrier, not the ambient degree, into the
relative universe in the rank cut. The tag is recomputed there. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Intro.Remark44.Bounded
open UltimateL.Sealing
open YesMetaZFC.Model.Forcing.Internal
universe u v

theorem gh_ready_pull {N : Structure.{u}} {M : Structure.{v}}
    (W : N.Models ZF) (Z : M.Models ZF) (e : FullMap N M)
    {S Y : N.Domain} (tr : M.TransitiveSet (e.map Y)) (sY : M.mem (e.map S) (e.map Y))
    (ready : GhReadyAt (M := M) (e.map S) (e.map Y) sY) :
    N.TransitiveSet Y ∧ ∃ h : N.mem S Y, GhReadyAt (M := N) S Y h := by
  have sub : N.TransitiveSet Y := fun a ha b hb =>
    e.mem.mp (tr _ (e.mem.mpr ha) _ (e.mem.mpr hb))
  have sy := e.mem.mp sY
  let L := rt_model_l Y ⟨⟨S,sy⟩⟩
  let U := rt_model_l (e.map Y) ⟨⟨e.map S,sY⟩⟩
  let j (x : L.Domain) : U.Domain := ⟨e.map x.val,e.mem.mpr x.property⟩
  have onto : Function.Surjective j := by
    intro y
    obtain ⟨a,ha,eq⟩ := (e.full Y y.val).mp y.property
    exact ⟨⟨a,ha⟩,Subtype.ext eq⟩
  let ρ : Env L 1 := ⟨fun _ => ⟨S,sy⟩,fun _ => ⟨S,sy⟩⟩
  have hit := formula_image_l j onto (fun _ _ => e.mem.symm) (ghReady_m .newest) ρ
  refine ⟨sub,sy,(ghReady_sat_l (rt_model_ext_l W.1 sub _) ρ .newest).mp (hit.mpr ?_)⟩
  exact (ghReady_sat_l (rt_model_ext_l Z.1 tr _) (image_env_l j ρ) .newest).mpr ready

variable {H : Structure.{0}} (Z : H.Models ZF) (d : RankCut Z)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => d.model Z
variable (k : K.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP k)

/-- Only minima inside the actual relative model of the chosen parameter
are used. Neither an ambient tag nor a well-order of the reals is required. -/
def GhMinimumAt (B R T : H.Domain) : Prop :=
  ∀ b r t : K.Domain, b.val = B → r.val = R → t.val = T →
    ∀ seed : Seed (M := K) b r t,
      let W := la_model_zf_l t k seed.transitive
      ∀ v F, Baire_d (kp_pair_l (ZF.modelsKP W)) v (seed.real k) →
        Fseq_space_d (kp_pair_l (ZF.modelsKP W)) v v F →
          GhDegreeMinimum W (seed.real k) F

set_option maxHeartbeats 900000 in
theorem gh_level_od_at {w r : K.Domain} {B T Y : H.Domain}
    (real : Baire_d J w r) (sub : H.MemberSubset B r.val)
    (tr : H.TransitiveSet Y) (ty : H.mem T Y) (ready : GhReadyAt (M := H) T Y ty)
    (minimum : GhMinimumAt Z d k B r.val T) : LevelODAt Z d k B r.val T Y := by
  intro b r' t eb er et seed y ey
  obtain rfl : r' = r := Subtype.ext er
  subst B T Y
  let L := relativeModel k t
  let W := la_model_zf_l t k seed.transitive
  have incl := la_inner_l k seed.transitive
  let e : FullMap L H := ⟨fun a => a.val.val,fun _ _ h => Subtype.ext (Subtype.ext h),by
    intro a z
    constructor
    · intro hz
      let c : K.Domain := ⟨z,v_transitive_l I d.rank _ a.val.property z hz⟩
      obtain ⟨x,hx,hc⟩ := (incl.full a c).mp hz
      exact ⟨x,hx,congrArg Subtype.val hc⟩
    · rintro ⟨x,hx,rfl⟩
      exact hx⟩
  let a : L.Domain := ⟨b,seed.contains_left k⟩
  obtain ⟨s,ss⟩ := seed_exists W a (seed.real k)
  have st : s.val = t := (ss.image k W incl).unique k seed
  have eq : e.map s = t.val := congrArg Subtype.val st
  have native : ∃ h : H.mem (e.map s) (e.map y), GhReadyAt (M := H) (e.map s) (e.map y) h := by
    rw [eq]
    exact ⟨ty,ready⟩
  obtain ⟨hs,rdy⟩ := native
  obtain ⟨trY,hS,good⟩ := gh_ready_pull W Z e tr hs rdy
  obtain ⟨v,hr⟩ := Wadge.reflect_reals k W incl (r := seed.real k) real
  obtain ⟨F,fin⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP W)) W hr.1 v
  obtain ⟨_,ord,tag⟩ := gh_degree_exists W (minimum b r' t rfl rfl rfl seed v F hr fin)
    (A := a) (fun x hx => sub x.val.val hx)
  exact gh_od_of_degree W hr fin (A := a) (fun x hx => sub x.val.val hx) ss trY hS good ord tag

/-- A surjected, ready carrier gives the original coded witness. The
Jensen index, its nonemptiness, its surjection and LevelODAt are derived. -/
theorem gh_coded_witness {w r x : K.Domain} {B T Y f : H.Domain}
    (real : Baire_d J w r) (sub : H.MemberSubset B r.val)
    (ub : LocalUBAt Z d w.val r.val B) (seed : Seed (M := H) B r.val T)
    (fn : H.IsSetFunctionFromTo I f r.val Y) (onto : H.IsSetSurjectiveOnto I f r.val Y)
    (tr : H.TransitiveSet Y) (ty : H.mem T Y) (ready : GhReadyAt (M := H) T Y ty)
    (law : DefinedOn (M := H) Y x.val) (minimum : GhMinimumAt Z d k B r.val T) :
    CodedWitness Z d k w r x := by
  obtain ⟨β,lim,lev,ht,_⟩ := gh_ready_limit Z tr ty ready
  exact codedWitness_of_level_surjection Z d k sub ub seed fn onto
    (fun a h => ((ht a).mp h).1) lim.2.1 lev law
    (gh_level_od_at Z d k real sub tr ty ready minimum)

#print axioms gh_ready_pull
#print axioms gh_level_od_at
#print axioms gh_coded_witness
end UltimateL.Intro.RankMarker
