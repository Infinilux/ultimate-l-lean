import UltimateL_WoodinGHConeRead
import UltimateL_WoodinGHContinuous
import UltimateL_WoodinWadgeAD
import YesMetaZFC.Model.SetTheory.Truth.SetTruthReals

/-! Genuine signed-degree windows and the certificate tie-break for
Woodin 4-1-1(1). The real oracle compared here is the main certificate,
not a package containing the auxiliary cross-certificate comparison. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive
open UltimateL.Sealing UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- Equality of signed degrees, not equality of the real-set oracles. -/
def GhNormSameDegree (R F A B : M.Domain) : Prop :=
  GhSignedReducible Z R F A B ∧ GhSignedReducible Z R F B A

/-- The actual downset of a seed generator. -/
def GhNormSeedDownset (R F B P : M.Domain) : Prop :=
  ∀ Y, M.mem Y P ↔ M.MemberSubset Y R ∧ GhSignedReducible Z R F Y B

theorem gh_norm_seed_downset_exists {R F B : M.Domain} :
    ∃ P, GhNormSeedDownset Z R F B P := by
  obtainₛ P,p := ⟪Y ∈ 𝒫(R) | GhRed_d(R,F,Y,B)⟫ using J
  exact ⟨P,p⟩

private theorem gh_norm_signed_trans {b : Basis M} {R A B C : M.Domain}
    (basis : b.Valid Z R) (ar : M.MemberSubset A R) (br : M.MemberSubset B R)
    (ab : GhSignedReducible Z R b.T A B) (bc : GhSignedReducible Z R b.T B C) :
    GhSignedReducible Z R b.T A C :=
  (gh_signed_iff_either_reduces Z basis.reals basis.finite ar).mpr
    (either_reduces_trans Z basis.reals
      ((gh_signed_iff_either_reduces Z basis.reals basis.finite ar).mp ab)
      ((gh_signed_iff_either_reduces Z basis.reals basis.finite br).mp bc))

private theorem gh_norm_signed_total {b : Basis M} {R A B : M.Domain}
    (basis : b.Valid Z R) (ad : AD_d J) (ar : M.MemberSubset A R) (br : M.MemberSubset B R) :
    GhSignedReducible Z R b.T A B ∨ GhSignedReducible Z R b.T B A := by
  obtain ⟨C,cm⟩ := cm_exists_l K R A
  rcases unary_wadge_semilinearity_of_ad Z basis.reals ad A B C ar br cm with ba | cb
  · exact .inr ((gh_signed_iff_either_reduces Z basis.reals basis.finite br).mpr (.inl ba))
  · obtain ⟨h,cont,read⟩ := cb
    refine .inl ((gh_signed_iff_either_reduces Z basis.reals basis.finite ar).mpr (.inr ⟨h,cont,?_⟩))
    intro x xr y yr xy
    exact ⟨fun xa yb => ((cm x).mp ((read x xr y yr xy).mpr yb)).2 xa,
      fun ny => Classical.byContradiction (fun nx => ny ((read x xr y yr xy).mp ((cm x).mpr ⟨xr,nx⟩)))⟩

/-- Degree-equivalent generators define exactly the same internal
set of real subsets; equality here is literal extensional equality. -/
theorem gh_norm_seed_downset_eq {b : Basis M} {R A B P Q : M.Domain}
    (basis : b.Valid Z R) (ar : M.MemberSubset A R) (br : M.MemberSubset B R)
    (same : GhNormSameDegree Z R b.T A B)
    (p : GhNormSeedDownset Z R b.T A P) (q : GhNormSeedDownset Z R b.T B Q) :
    P = Q := by
  apply Z.1.eq_of_same_members
  intro Y
  exact (p Y).trans ((and_congr_right fun yr =>
    ⟨fun ya => gh_norm_signed_trans Z basis yr ar ya same.1,
      fun yb => gh_norm_signed_trans Z basis yr br yb same.2⟩).trans (q Y).symm)

/-- The degree window is computed using the actual internal set of
all signed reductions; legality is a filter on this common window. -/
def GhNormDegreeWindow (R F H W : M.Domain) : Prop :=
  ∀ Y, M.mem Y W ↔ M.MemberSubset Y R ∧ GhNormSameDegree Z R F H Y

theorem gh_norm_degree_window_exists {R F H : M.Domain} :
    ∃ W, GhNormDegreeWindow Z R F H W := by
  obtainₛ W,p := ⟪Y ∈ 𝒫(R) | GhRed_d(R,F,H,Y) ∧ GhRed_d(R,F,Y,H)⟫ using J
  exact ⟨W,p⟩

theorem gh_norm_degree_window_eq {b : Basis M} {R H H' W W' : M.Domain}
    (basis : b.Valid Z R) (hR : M.MemberSubset H R) (h'R : M.MemberSubset H' R)
    (hh' : GhNormSameDegree Z R b.T H H') (a : GhNormDegreeWindow Z R b.T H W)
    (a' : GhNormDegreeWindow Z R b.T H' W') : W=W' := by
  apply Z.1.eq_of_same_members
  intro Y
  refine (a Y).trans ((and_congr_right fun yR => ?_).trans (a' Y).symm)
  exact ⟨fun ⟨hy,yh⟩ =>
    ⟨gh_norm_signed_trans Z basis h'R hR hh'.2 hy, gh_norm_signed_trans Z basis yR hR yh hh'.1⟩,
    fun ⟨hy,yh⟩ =>
    ⟨gh_norm_signed_trans Z basis hR h'R hh'.1 hy, gh_norm_signed_trans Z basis yR h'R yh hh'.2⟩⟩

def GhNormConeReal {b : Basis M} (R H r Y : M.Domain) : Prop :=
  M.mem r R ∧ GhReadCone Z b.w R b.T b.U b.V b.E b.d H r Y

theorem gh_norm_cone_real_sound {b : Basis M} {R H r Y : M.Domain}
    (h : GhNormConeReal Z (b:=b) R H r Y) : GhSignedReducible Z R b.T Y H := by
  obtain ⟨_,_,_,f,X,_,_,c,h,p⟩ := h
  rcases h with ⟨_,rfl⟩ | ⟨_,cm⟩
  · exact .inl ⟨f,c,p⟩
  · exact .inr ⟨X,f,cm,c,p⟩

/-- Every actual member of the degree window has a real continuous
preimage code. These codes need not agree across two different oracles. -/
theorem gh_norm_degree_window_real {b : Basis M} {R H W Y : M.Domain}
    (basis : b.Valid Z R) (w : GhNormDegreeWindow Z R b.T H W) :
    M.mem Y W ↔ M.MemberSubset Y R ∧ ∃ r,
      GhNormConeReal Z (b:=b) R H r Y ∧ GhSignedReducible Z R b.T H Y := by
  refine (w Y).trans (and_congr_right fun _ => ?_)
  exact ⟨fun h => by
    obtain ⟨r,rr,code⟩ := gh_read_cone Z basis h.2
    exact ⟨r,⟨rr,code⟩,h.1⟩,
    fun ⟨_,code,hy⟩ => ⟨hy,gh_norm_cone_real_sound Z code⟩⟩

/-- The values recorded by a genuine candidate after collapse.
No collapse presentation or set of names is used as a comparison key. -/
structure GhNormGenuineFrame (R F H B P S β U t : M.Domain) : Prop where
  mainSubset : M.MemberSubset H R
  generatorSubset : M.MemberSubset B R
  downset : GhNormSeedDownset Z R F B P
  seed : Seed (M:=M) P R S
  level : Ja_d (M:=M) S β U
  tagOrdinal : M.IsOrdinal t
  tagInLevel : M.mem t U
  realsInLevel : M.MemberSubset R U

/-- Lexicographic comparison after collapsing the stage and tag names.
The leading rank is compared by actual reducibility in both signs. -/
def GhNormEarlierKey (R F B β t B' β' t' : M.Domain) : Prop :=
  (GhSignedReducible Z R F B B' ∧ ¬ GhSignedReducible Z R F B' B) ∨
    (GhNormSameDegree Z R F B B' ∧ (M.mem β β' ∨ (β = β' ∧ M.mem t t')))

def GhNormEligible (R F : M.Domain)
    (legal : M.Domain → M.Domain → M.Domain → M.Domain → Prop) (H B β t : M.Domain) : Prop :=
  legal H B β t ∧ ∃ P S U, GhNormGenuineFrame Z R F H B P S β U t

/-- Only real-coded preimages of the current main H are tested. This
does not assume the competing canonical certificates are equivalent.
The proof below derives the common window from these local tests. -/
structure GhNormCanonicalFrame {b : Basis M} (R : M.Domain)
    (legal : M.Domain → M.Domain → M.Domain → M.Domain → Prop)
    (H B P S β U t : M.Domain) : Prop where
  legal_core : legal H B β t
  genuine : GhNormGenuineFrame Z R b.T H B P S β U t
  minimum_main : ∀ r H' B' β' t', GhNormConeReal Z (b:=b) R H r H' →
    GhNormEligible Z R b.T legal H' B' β' t' → GhSignedReducible Z R b.T H H'
  minimum_key : ∀ r H' B' β' t', GhNormConeReal Z (b:=b) R H r H' →
    GhSignedReducible Z R b.T H H' → GhNormEligible Z R b.T legal H' B' β' t' →
    ¬ GhNormEarlierKey Z R b.T B' β' t' B β t

/-- The minimum-main test against genuine real-coded candidates yields
both reductions; then applying both local key tests proves equality
of the actual seed, actual Jensen layer, and ordinal tag. -/
theorem gh_norm_certificate_key_eq {b : Basis M} {R H H' B B' P P' S S' β β' U U' t t' : M.Domain}
    {legal : M.Domain → M.Domain → M.Domain → M.Domain → Prop}
    (basis : b.Valid Z R) (ad : AD_d J)
    (a : GhNormCanonicalFrame Z (b:=b) R legal H B P S β U t)
    (a' : GhNormCanonicalFrame Z (b:=b) R legal H' B' P' S' β' U' t') :
    GhNormSameDegree Z R b.T H H' ∧ GhNormSameDegree Z R b.T B B' ∧
      P=P' ∧ S=S' ∧ β=β' ∧ U=U' ∧ t=t' := by
  have e : GhNormEligible Z R b.T legal H B β t := ⟨a.legal_core,P,S,U,a.genuine⟩
  have e' : GhNormEligible Z R b.T legal H' B' β' t' := ⟨a'.legal_core,P',S',U',a'.genuine⟩
  have h₁ (red : GhSignedReducible Z R b.T H' H) :
      ∃ r, GhNormConeReal Z (b:=b) R H r H' := gh_read_cone Z basis red
  have h₂ (red : GhSignedReducible Z R b.T H H') :
      ∃ r, GhNormConeReal Z (b:=b) R H' r H := gh_read_cone Z basis red
  have hh : GhNormSameDegree Z R b.T H H' := by
    rcases gh_norm_signed_total Z basis ad a.genuine.mainSubset a'.genuine.mainSubset with red | red
    · obtain ⟨r,rc⟩ := h₂ red
      exact ⟨red,a'.minimum_main r H B β t rc e⟩
    · obtain ⟨r,rc⟩ := h₁ red
      exact ⟨a.minimum_main r H' B' β' t' rc e',red⟩
  obtain ⟨r,rc⟩ := h₁ hh.2
  obtain ⟨r',rc'⟩ := h₂ hh.1
  have no : ¬ GhNormEarlierKey Z R b.T B β t B' β' t' :=
    a'.minimum_key r' H B β t rc' hh.2 e
  have no' : ¬ GhNormEarlierKey Z R b.T B' β' t' B β t :=
    a.minimum_key r H' B' β' t' rc hh.1 e'
  have bb : GhNormSameDegree Z R b.T B B' := by
    classical
    rcases gh_norm_signed_total Z basis ad a.genuine.generatorSubset a'.genuine.generatorSubset with red | red
    · exact ⟨red,Classical.byContradiction fun n => no (.inl ⟨red,n⟩)⟩
    · exact ⟨Classical.byContradiction (fun n => no' (.inl ⟨red,n⟩)),red⟩
  have βeq : β=β' := by
    rcases KP.ordinal_trichotomy_l K a.genuine.level.1 a'.genuine.level.1 with eq | lt | gt
    · exact eq
    · exact (no (.inr ⟨bb,.inl lt⟩)).elim
    · exact (no' (.inr ⟨⟨bb.2,bb.1⟩,.inl gt⟩)).elim
  have teq : t=t' := by
    rcases KP.ordinal_trichotomy_l K a.genuine.tagOrdinal a'.genuine.tagOrdinal with eq | lt | gt
    · exact eq
    · exact (no (.inr ⟨bb,.inr ⟨βeq,lt⟩⟩)).elim
    · exact (no' (.inr ⟨⟨bb.2,bb.1⟩,.inr ⟨βeq.symm,gt⟩⟩)).elim
  have peq := gh_norm_seed_downset_eq Z basis a.genuine.generatorSubset a'.genuine.generatorSubset
    bb a.genuine.downset a'.genuine.downset
  have seq' : S=S' := Seed.unique Z a.genuine.seed (peq.symm ▸ a'.genuine.seed)
  have ueq : U=U' := by
    subst S' β'
    exact ja_value_unique_l S (ZF.models_kpi_l Z) a.genuine.level.2 a'.genuine.level.2
  exact ⟨hh,bb,peq,seq',βeq,ueq,teq⟩

/-- Evaluate the same fixed, three-slot formula as named Jensen
reflection: column z, row r, ordinal tag t. The marked test parameters
x,f,g enter the legality check, not the relative formula itself. -/
noncomputable def GhNormActualChi (χ : Formula 1 3) (U t r z : M.Domain) : Prop :=
  St_d U χ (fun i => [z,r,t].get i)

/-- Pointwise agreement of the actual readback, not an assumption that
decoded names or whole certificates agree. The same fixed χ receives
exactly x,f,g and the two real inputs; no chosen successful graph is
supplied to the formula. -/
theorem gh_norm_canonical_actual_chi_agree {b : Basis M} {R H H' B B' P P' S S' β β' U U' t t' : M.Domain}
    {legal : M.Domain → M.Domain → M.Domain → M.Domain → Prop}
    (basis : b.Valid Z R) (ad : AD_d J)
    (a : GhNormCanonicalFrame Z (b:=b) R legal H B P S β U t)
    (a' : GhNormCanonicalFrame Z (b:=b) R legal H' B' P' S' β' U' t')
    (χ : Formula 1 3) :
    ∀ r z, GhNormActualChi χ U t r z ↔ GhNormActualChi χ U' t' r z := by
  obtain ⟨_,_,_,_,_,rfl,rfl⟩ := gh_norm_certificate_key_eq Z basis ad a a'
  exact fun _ _ => Iff.rfl

#print axioms gh_norm_seed_downset_eq
#print axioms gh_norm_degree_window_real
#print axioms gh_norm_degree_window_eq
#print axioms gh_norm_certificate_key_eq
#print axioms gh_norm_canonical_actual_chi_agree
end UltimateL.Intro.RankMarker