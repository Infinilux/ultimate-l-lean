import UBLocalLengthBound

namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Internal LargeCardinal Descriptive Pmax
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "k" => ZF.modelsKP W
local_alias "J" => kp_pair_l k

include Z W in
/-- Use the original local prewellorder proof itself and move up
within the true Theta. The extra strict room σ<μ is not assumed. -/
theorem local_strict_carrier (e : FullMap N M) (inner : Im_d e.map)
    {w R B D θ Q : N.Domain}
    (real : Baire_d J w R) (th : Theta J R θ)
    (upper : Baire_d I (e.map w) (e.map R)) (ad : AD_d I)
    (words : Fseq_space_d J w w Q) :
    ∃ σ μ, N.mem σ μ ∧ N.mem μ θ ∧ N.IsOrdinal σ ∧ N.IsOrdinal μ ∧ N.MemberSubset w μ ∧
      (∀ C, M.MemberSubset C (e.map μ) → ∃ c, e.map c=C) ∧
      (∀ α, GhClosedRankBelow Z (e.map R) (e.map Q) (e.map D) α → M.MemberSubset α (e.map σ)) := by
  have wordsM := image_fseq_l W Z e.map e.inj e.full real.1 upper.1 words
  obtain ⟨σ,sθ,bound⟩ := gh_local_delta_bound_zhu Z W e inner real th upper wordsM (B:=B) (D:=D)
  obtain ⟨ν,vθ,sv⟩ := (gh_theta_limit W real th).2.2 σ sθ
  obtain ⟨μ,f,mo,wle,vle,fn,onto⟩ := gh_seed_norm W real th vθ
  have sμ : N.mem σ μ := vle.elim (fun eq=>eq ▸ sv) (fun vμ=>mo.transitive ν vμ σ sv)
  have wμ : N.MemberSubset w μ := wle.elim (fun eq=>eq ▸ fun _ h=>h) mo.transitive.memberSubset
  obtain ⟨id,inj,_⟩ := ZF.exists_identityBijection W J μ
  have ambient := KP.kp_function_from_to_image_l k K e.map e.inj e.full fn
  have upperμ := (KP.kp_ord_image_l k K e.map e.inj e.full).mp mo
  obtain ⟨P,_,pow⟩ := gh_coded_powerset_ad Z k e upper ad upperμ ambient.1.2
    (Wadge.move_onto W Z e.inj e.full onto) inj
  exact ⟨σ,μ,sμ,surjection_below_theta W th mo fn onto,th.1.mem sθ,mo,wμ,
    fun C cs=>let ⟨c,_,ec⟩ := (e.full P C).mp ((pow C).mpr cs); ⟨c,ec⟩,
    fun α h=>bound α (.inr h)⟩

include Z W in
/-- Every real set of an inner AD model with its true Theta and
one actual Suslin tree in the same-reals AD overmodel is infinity-Borel
in the original inner model. No set-code or projection witness is
assumed to descend; both are constructed here. -/
theorem local_infinity_borel_of_suslin (e : FullMap N M) (inner : Im_d e.map)
    {w R B θ : N.Domain} (real : Baire_d J w R) (th : Theta J R θ)
    (upper : Baire_d I (e.map w) (e.map R)) (ad : AD_d I) (dc : Dc_d I (e.map w))
    (br : N.MemberSubset B R)
    {Λ Y F T : M.Domain} (oΛ : M.IsOrdinal Λ) (pair : M.IsCartesianProduct I Y (e.map w) Λ)
    (fs : Fseq_space_d I (e.map w) Y F) (tree : Tree_d F T)
    (read : ∀ x, M.mem x (e.map R) → (Tp_projection_d I (e.map w) (e.map w) Y F T x ↔ M.mem x (e.map B))) :
    ∃ τ S, N.IsOrdinal τ ∧ N.MemberSubset S τ ∧
      ((∀ x, N.mem x R → ∀ U (seed : Seed (M:=N) S x U), (N.mem x B ↔ LocalRootRead W seed)) ∨
       (∀ x, N.mem x R → ∀ U (seed : Seed (M:=N) S x U), (N.mem x B ↔ LocalRankRead W seed))) := by
  obtain ⟨Q,words⟩ := ZF.fseq_space_exists_l J W real.1 w
  obtainₛ D,nd := ⟪x ∈ R | ¬ x ∈ B⟫
  have wordsM := image_fseq_l W Z e.map e.inj e.full real.1 upper.1 words
  have comp : Cm_d (e.map R) (e.map B) (e.map D) := by
    intro x
    constructor
    · intro xd
      obtain ⟨y,yd,rfl⟩ := (e.full D x).mp xd
      exact ⟨e.mem.mpr ((nd y).mp yd).1,not_congr e.mem |>.mpr ((nd y).mp yd).2⟩
    · rintro ⟨xr,xb⟩
      obtain ⟨y,yr,rfl⟩ := (e.full R x).mp xr
      exact e.mem.mpr ((nd y).mpr ⟨yr,(not_congr e.mem).mp xb⟩)
  obtain ⟨σ,μ,sμ,mθ,os,om,wm,powers,bound⟩ :=
    local_strict_carrier Z W e inner real th upper ad words (B:=B) (D:=D)
  obtain ⟨κ,U,E,C,L,p,oκ,uκ,pu,wf,lb,law⟩ :=
    suslin_finite_boolean_diagram Z dc upper oΛ pair fs tree
  have labs : ∀ p t, Rd_entry_d p t L → M.mem t (e.map Q) := by
    intro p t pt
    obtain ⟨n,nw,fn⟩ := lb p t pt
    exact (wordsM t).mpr ⟨n,nw,fn0_function_l K fn⟩
  have oσ := (KP.kp_ord_image_l k K e.map e.inj e.full).mp os
  have oμ := (KP.kp_ord_image_l k K e.map e.inj e.full).mp om
  have wμ := (image_subset_iff_l e.map e.inj e.full).mpr wm
  have h := compressed_diagram Z upper wordsM ad ((image_subset_iff_l e.map e.inj e.full).mpr br)
    comp bound oμ wμ oσ (e.mem.mpr sμ) oκ uκ pu wf labs
    (fun x xr V sem=>(law x xr V sem).trans (read x xr))
  exact local_infinity_borel_of_compressed Z W e inner real.1 real upper om wm words powers h

#print axioms local_strict_carrier
#print axioms local_infinity_borel_of_suslin
end UltimateL.HODSeat.UBScaleSource
