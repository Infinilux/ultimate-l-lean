import ColumnCapsuleFrame
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

def VpCapsuleFrameAt (w B : M.Domain) : Prop :=
  ∃R A S p,M.mem R B∧M.mem A B∧M.mem p B∧VpFiniteSeed (M:=M) A R S p∧
    (∃sb:M.mem S B,GhReadyAt (M:=M) S B sb)∧
    ∀r,M.mem r R↔M.mem r B∧Fn0_d w w r

include Z in
/-- Exact formula read in the actual transitive carrier; bounded
finite seed and real function tests are evaluated in ambient ZF,
not treated as ZF axioms in the carrier. -/
theorem vp_capsule_frame_truth {w B : M.Domain} (bt : M.TransitiveSet B) (wb : M.mem w B) :
    Formula.satisfies (⟨fun _=>⟨w,wb⟩,fun _=>⟨w,wb⟩⟩ : Env (rt_model_l B ⟨⟨w,wb⟩⟩) 1)
      vp_capsule_frame_m ↔ VpCapsuleFrameAt w B := by
  let ne : Nonempty {x // M.mem x B} := ⟨⟨w,wb⟩⟩
  let N := rt_model_l B ne
  let ρ : Env N 1 := ⟨fun _=>⟨w,wb⟩,fun _=>⟨w,wb⟩⟩
  let ext := rt_model_ext_l Z.1 bt ne
  change Formula.satisfies ρ vp_capsule_frame_m↔_
  simp only [vp_capsule_frame_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,Formula.satisfies_forall_iff]
  have seed (R A S p : N.Domain) :
      Formula.satisfies ((((ρ.push R).push A).push S).push p) (vpFiniteSeed_m (.bound 2) (.bound 3) (.bound 1) (.bound 0)) ↔
      VpFiniteSeed (M:=M) A.val R.val S.val p.val := by
    exact (rt_model_delta_l bt ne (vpFiniteSeed_delta (.bound 2) (.bound 3) (.bound 1) (.bound 0)) _).trans
      (vpFiniteSeed_sat_l Z Z _ ..)
  have readR (R A S p : N.Domain) :
      (∀r:N.Domain,Formula.satisfies (((((ρ.push R).push A).push S).push p).push r)
        (.iff (.mem .newest (.bound 4)) (fn0_m (.bound 5) (.bound 5) .newest))) ↔
      ∀r,M.mem r R.val↔M.mem r B∧Fn0_d w w r := by
    have abs (r:N.Domain) :
        Formula.satisfies (((((ρ.push R).push A).push S).push p).push r)
          (fn0_m (.bound 5) (.bound 5) .newest)↔Fn0_d w w r.val :=
      (rt_model_delta_l bt ne (fn0_delta_l (.bound 5) (.bound 5) .newest) _).trans
        (fn0_sat_l Z.1 _ ..)
    have eq (r:N.Domain) : Formula.satisfies (((((ρ.push R).push A).push S).push p).push r)
      (.iff (.mem .newest (.bound 4)) (fn0_m (.bound 5) (.bound 5) .newest))↔
        (M.mem r.val R.val↔Fn0_d w w r.val) := by
      refine (Formula.satisfies_iff_iff ..).trans ?_
      exact iff_congr Iff.rfl (abs r)
    constructor
    · intro h r
      exact ⟨fun rr=>⟨bt R.val R.property r rr,((eq ⟨r,bt R.val R.property r rr⟩).mp (h ⟨r,bt R.val R.property r rr⟩)).mp rr⟩,
        fun ⟨rb,rf⟩=>((eq ⟨r,rb⟩).mp (h ⟨r,rb⟩)).mpr rf⟩
    · intro h r
      exact (eq r).mpr ⟨fun rr=>((h r.val).mp rr).2,fun rf=>(h r.val).mpr ⟨r.property,rf⟩⟩
  constructor
  · rintro ⟨R,A,S,p,hs,hr,hall⟩
    have ok := (ghReady_sat_l ext ((((ρ.push R).push A).push S).push p) (.bound 1)).mp hr
    exact ⟨R.val,A.val,S.val,p.val,R.property,A.property,p.property,(seed R A S p).mp hs,
      ⟨S.property,ok⟩,(readR R A S p).mp hall⟩
  · rintro ⟨R,A,S,p,rb,ab,pb,hs,⟨sb,ok⟩,hall⟩
    let R' : N.Domain := ⟨R,rb⟩
    let A' : N.Domain := ⟨A,ab⟩
    let S' : N.Domain := ⟨S,sb⟩
    let p' : N.Domain := ⟨p,pb⟩
    exact ⟨R',A',S',p',(seed R' A' S' p').mpr hs,
      (ghReady_sat_l ext ((((ρ.push R').push A').push S').push p') (.bound 1)).mpr ok,
      (readR R' A' S' p').mpr hall⟩

/-- The fixed root and the full local real-domain frame, plus exact
raw extensional congruence to make the later collapse elementary. -/
noncomputable def vp_capsule_m : Formula 1 2 :=
  .conj (vp_capsule_frame_m.bind (fun _=>.bound 0))
    (.conj ((gh_raw_od_m decode).bind (fun _=>.bound 1))
      (gh_raw_congr_m.bind (fun _=>.bound 0)))
theorem vp_capsule_closed : vp_capsule_m.FreeClosed := by
  exact ⟨(Definitional.Formula.freeClosed_bind_iff_of_closed _ (fun _=>rfl) _).mpr vp_capsule_frame_closed,
    (Definitional.Formula.freeClosed_bind_iff_of_closed _ (fun _=>rfl) _).mpr (gh_raw_od_closed decode decode_closed),
    (Definitional.Formula.freeClosed_bind_iff_of_closed _ (fun _=>rfl) _).mpr gh_raw_congr_closed⟩

include Z in
theorem vp_capsule_truth {w x B : M.Domain} (bt : M.TransitiveSet B) (wb : M.mem w B) (xb : M.mem x B) :
    Formula.satisfies (⟨fun i=>[⟨w,wb⟩,⟨x,xb⟩].get i,fun _=>⟨w,wb⟩⟩ :
        Env (rt_model_l B ⟨⟨w,wb⟩⟩) 2) vp_capsule_m↔
      VpCapsuleFrameAt w B∧GhNativeRootDecoder (M:=M) B x decode := by
  let N := rt_model_l B ⟨⟨w,wb⟩⟩
  let ρ : Env N 2 := ⟨fun i=>[⟨w,wb⟩,⟨x,xb⟩].get i,fun _=>⟨w,wb⟩⟩
  have r₀ := Formula.satisfies_bind_closed_l ⟨vp_capsule_frame_m,vp_capsule_frame_closed⟩ ρ
    (.bound 0) (fun _=>.bound 0)
  have r₁ := Formula.satisfies_bind_closed_l ⟨gh_raw_od_m decode,gh_raw_od_closed decode decode_closed⟩ ρ
    (.bound 1) (fun _=>.bound 1)
  have r₂ := Formula.satisfies_bind_closed_l ⟨gh_raw_congr_m,gh_raw_congr_closed⟩ ρ
    (.bound 0) (fun _=>.bound 0)
  have cong : Formula.satisfies (⟨fun _=>⟨w,wb⟩,fun _=>⟨w,wb⟩⟩ : Env N 1) gh_raw_congr_m := by
    apply (gh_raw_congr_read (⟨w,wb⟩ : N.Domain)).mpr
    intro a b eq o ao
    have h : a=b := (rt_model_ext_l Z.1 bt _).eq_of_same_members a b eq
    exact h ▸ ao
  change Formula.satisfies ρ vp_capsule_m↔_
  simp only [vp_capsule_m,Formula.satisfies_conj_iff,r₀,r₁,r₂]
  exact ⟨fun ⟨p,q,_⟩=>⟨(vp_capsule_frame_truth Z bt wb).mp p,⟨xb,q⟩⟩,
    fun ⟨p,⟨_,q⟩⟩=>⟨(vp_capsule_frame_truth Z bt wb).mpr p,q,cong⟩⟩

#print axioms vp_capsule_frame_truth
#print axioms vp_capsule_truth
end UltimateL.RouteCol

