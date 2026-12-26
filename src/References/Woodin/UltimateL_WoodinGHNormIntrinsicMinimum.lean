import UltimateL_WoodinGHNormIntrinsicWitness
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable (eval : Rt_form_m 4)

set_predicate GhNormWindowRaw / ghNormWindowRaw_m (w R I x f g H₀ H B β t) in M using Z, J, K, Z.1, eval :=
  ⟪GhRed_d(R,I,H₀,H) ∧ GhRed_d(R,I,H,H₀) ∧ GhNormActualRaw(w,R,I,x,f,g,H,B,β,t)⟫

set_predicate GhNormDoubleRaw / ghNormDoubleRaw_m (w R I x f g H₀ B₀ H B β t) in M using Z, J, K, Z.1, eval :=
  ⟪GhRed_d(R,I,B₀,B) ∧ GhRed_d(R,I,B,B₀) ∧ GhNormWindowRaw(w,R,I,x,f,g,H₀,H,B,β,t)⟫

set_predicate GhNormStageAdmitted / ghNormStageAdmitted_m (w R I x f g H₀ B₀ β) in M using Z, J, K, Z.1, eval :=
  ⟪∃ H B t, GhNormDoubleRaw(w,R,I,x,f,g,H₀,B₀,H,B,β,t)⟫

set_predicate GhNormTagAdmitted / ghNormTagAdmitted_m (w R I x f g H₀ B₀ β t) in M using Z, J, K, Z.1, eval :=
  ⟪∃ H B, GhNormDoubleRaw(w,R,I,x,f,g,H₀,B₀,H,B,β,t)⟫

private theorem raw_genuine {w R I x f g H B β t : M.Domain}
    (h : GhNormActualRaw Z eval w R I x f g H B β t) :
    ∃ P S D, GhNormGenuineFrame Z R I H B P S β D t := by
  obtain ⟨_,P,S,D,_,_,_,o,_⟩ := h
  exact ⟨P,S,D,o.1,o.2.1,o.2.2.1,o.2.2.2.1,o.2.2.2.2.1,
    o.2.2.2.2.2.1,o.2.2.2.2.2.2.1,o.2.2.2.2.2.2.2⟩

private theorem least_stage {w R I x f g H₀ B₀ β : M.Domain} (o : M.IsOrdinal β)
    (hit : GhNormStageAdmitted Z eval w R I x f g H₀ B₀ β) :
    ∃ a, GhNormStageAdmitted Z eval w R I x f g H₀ B₀ a ∧
      ∀ i, M.mem i a → ¬ GhNormStageAdmitted Z eval w R I x f g H₀ B₀ i := by
  let φ : UnarySchema 8 := ⟨closedₛ ghNormStageAdmitted_m eval (.bound 1) (.bound 2) (.bound 3)
      (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) .newest⟩
  let ρ : Env M 8 := ⟨fun i => [w,R,I,x,f,g,H₀,B₀].get i,fun _ => R⟩
  have p a : φ.denote ρ a ↔ GhNormStageAdmitted Z eval w R I x f g H₀ B₀ a := by
    simp only [schema_eval,φ,ghNormStageAdmitted_sat_l Z eval]
    rfl
  obtain ⟨a,_,ha,low⟩ := ZF.ordinal_min_l Z φ ρ o ((p _).mpr hit)
  exact ⟨a,(p a).mp ha,fun i ia hi => low i ia ((p i).mpr hi)⟩

private theorem least_tag {w R I x f g H₀ B₀ β t : M.Domain} (o : M.IsOrdinal t)
    (hit : GhNormTagAdmitted Z eval w R I x f g H₀ B₀ β t) :
    ∃ a, GhNormTagAdmitted Z eval w R I x f g H₀ B₀ β a ∧
      ∀ i, M.mem i a → ¬ GhNormTagAdmitted Z eval w R I x f g H₀ B₀ β i := by
  let φ : UnarySchema 9 := ⟨closedₛ ghNormTagAdmitted_m eval (.bound 1) (.bound 2) (.bound 3)
      (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) .newest⟩
  let ρ : Env M 9 := ⟨fun i => [w,R,I,x,f,g,H₀,B₀,β].get i,fun _ => R⟩
  have p a : φ.denote ρ a ↔ GhNormTagAdmitted Z eval w R I x f g H₀ B₀ β a := by
    simp only [schema_eval,φ,ghNormTagAdmitted_sat_l Z eval]
    rfl
  obtain ⟨a,_,ha,low⟩ := ZF.ordinal_min_l Z φ ρ o ((p _).mpr hit)
  exact ⟨a,(p a).mp ha,fun i ia hi => low i ia ((p i).mpr hi)⟩

set_option maxHeartbeats 850000 in
/-- Minimize the actual main oracle first. In its entire signed-degree
window minimize the generator, then stage and tag. Keep the representative
attaining all four minima, not the preliminary representative H₀. -/
theorem gh_norm_actual_raw_minimum {b : Basis M} {R x f g : M.Domain}
    (bs : b.Valid Z R) (mn : GhDegreeMinimum Z R b.T)
    (start : ∃ H B β t, GhNormActualRaw Z eval b.w R b.T x f g H B β t) :
    ∃ H B P S β D t, GhNormCanonicalFrame Z (b:=b) R (GhNormActualRaw Z eval b.w R b.T x f g)
      H B P S β D t ∧ GhNormCertPassingRow Z b.w R b.T x f g eval H := by
  let I := b.T
  let w := b.w
  let legal := GhNormActualRaw Z eval w R I x f g
  have subs {H B β t} (h : legal H B β t) : M.MemberSubset H R ∧ M.MemberSubset B R := by
    obtain ⟨_,_,_,a⟩ := raw_genuine Z eval h
    exact ⟨a.mainSubset,a.generatorSubset⟩
  have trans {A B C : M.Domain} (ar : M.MemberSubset A R) (br : M.MemberSubset B R)
      (ab : GhSignedReducible Z R I A B) (bc : GhSignedReducible Z R I B C) :
      GhSignedReducible Z R I A C :=
    (gh_signed_iff_either_reduces Z bs.reals bs.finite ar).mpr (either_reduces_trans Z bs.reals
      ((gh_signed_iff_either_reduces Z bs.reals bs.finite ar).mp ab)
      ((gh_signed_iff_either_reduces Z bs.reals bs.finite br).mp bc))
  have refl {A : M.Domain} (ar : M.MemberSubset A R) : GhSignedReducible Z R I A A :=
    (gh_signed_iff_either_reduces Z bs.reals bs.finite ar).mpr (.inl (reduces_refl Z bs.reals))
  obtainₛ C,memC := ⟪H ∈ 𝒫(R) | ∃ B β t, GhNormActualRaw[eval] (w,R,I,x,f,g,H,B,β,t)⟫ using J
  obtain ⟨H₁,B₁,β₁,t₁,h₁⟩ := start
  obtain ⟨H₀,hC,mH⟩ := mn C (fun H h => ((memC H).mp h).1)
    ⟨H₁,(memC H₁).mpr ⟨(subs h₁).1,B₁,β₁,t₁,h₁⟩⟩
  obtain ⟨hs₀,B₂,β₂,t₂,h₂⟩ := (memC H₀).mp hC
  have minH {H B β t} (h : legal H B β t) := mH H ((memC H).mpr ⟨(subs h).1,B,β,t,h⟩)
  obtainₛ C₂,memB := ⟪B ∈ 𝒫(R) | ∃ H β t, GhNormWindowRaw[eval] (w,R,I,x,f,g,H₀,H,B,β,t)⟫ using J
  obtain ⟨B₀,bC,mB⟩ := mn C₂ (fun B h => ((memB B).mp h).1)
    ⟨B₂,(memB B₂).mpr ⟨(subs h₂).2,H₀,β₂,t₂,refl hs₀,refl hs₀,h₂⟩⟩
  obtain ⟨bs₀,H₃,β₃,t₃,win₃⟩ := (memB B₀).mp bC
  have minB {H B β t} (wH : GhNormWindowRaw Z eval w R I x f g H₀ H B β t) :=
    mB B ((memB B).mpr ⟨(subs wH.2.2).2,H,β,t,wH⟩)
  obtain ⟨_,_,_,h₃⟩ := raw_genuine Z eval win₃.2.2
  obtain ⟨β,stage,ls⟩ := least_stage Z eval h₃.level.1
    (show GhNormStageAdmitted Z eval w R I x f g H₀ B₀ β₃ from ⟨H₃,B₀,t₃,refl bs₀,refl bs₀,win₃⟩)
  obtain ⟨H₄,B₄,t₄,stage₄⟩ := stage
  obtain ⟨_,_,_,h₄⟩ := raw_genuine Z eval stage₄.2.2.2.2
  obtain ⟨t,chosen,ltag⟩ := least_tag Z eval h₄.tagOrdinal
    (show GhNormTagAdmitted Z eval w R I x f g H₀ B₀ β t₄ from ⟨H₄,B₄,stage₄⟩)
  obtain ⟨H,B,b₀b,bb₀,h₀h,hh₀,law⟩ := chosen
  obtain ⟨P,S,D,genuine⟩ := raw_genuine Z eval law
  refine ⟨H,B,P,S,β,D,t,⟨law,genuine,?_,?_⟩,(gh_norm_admitted_pass_iff Z eval ..).mp law.1⟩
  · intro r H' B' β' t' _ e
    exact trans genuine.mainSubset hs₀ hh₀ (minH e.1)
  · intro r H' B' β' t' code _ e
    have h'R := (subs e.1).1
    have b'R := (subs e.1).2
    have h'h := gh_norm_cone_real_sound Z code
    have win : GhNormWindowRaw Z eval w R I x f g H₀ H' B' β' t' :=
      ⟨minH e.1,trans h'R genuine.mainSubset h'h hh₀,e.1⟩
    have b₀b' := minB win
    have bb' := trans genuine.generatorSubset bs₀ bb₀ b₀b'
    rintro (bad|⟨same,step⟩)
    · exact bad.2 bb'
    · have both : GhNormDoubleRaw Z eval w R I x f g H₀ B₀ H' B' β' t' :=
        ⟨b₀b',trans b'R genuine.generatorSubset same.1 bb₀,win⟩
      rcases step with earlier | ⟨rfl,earlier⟩
      · exact ls β' earlier ⟨H',B',t',both⟩
      · exact ltag t' earlier ⟨H',B',both⟩

#print axioms gh_norm_actual_raw_minimum
end UltimateL.Intro.RankMarker