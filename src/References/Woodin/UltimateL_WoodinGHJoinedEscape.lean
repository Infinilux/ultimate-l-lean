import UltimateL_WoodinGHTracedScaleSource
import UltimateL_WoodinGHUnionOldThreshold
import UltimateL_WoodinGHUnionTraceGap

/-! A two-code comparison at one omitted Wadge degree.
For N ⊆ D ⊆ V with the same reals, AD in D and a native non-SCS set Y in N,
any two joined comparison codes in D of external semiscales for Y and its
complement include one strictly above **every** real set in N. No real-set
closure of N under arbitrary V- or D-scales is used. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded

variable {N D V : Structure.{0}} (W : N.Models ZF) (Z : D.Models ZF) (B : V.Models ZF)
variable (e : FullMap N D) (j : FullMap D V)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "P" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP B)
variable {w R Y U : N.Domain} {K L : D.Domain}
variable (lo : Baire_d I w R) (hi : Baire_d P (e.map w) (e.map R))

/-- In V the scale can have genuinely external ordinal labels.
Only a real comparison code for all its rows is in D. -/
def GhJoinedExternalScale (v r A Q : D.Domain) : Prop :=
  D.MemberSubset Q r ∧
    ∃ κ T C, V.IsOrdinal κ ∧ V.IsFunctionSpace J T (j.map v) κ ∧
      V.IsSetFunctionFromTo J C (j.map A) T ∧
      ScaleCoordinateLimit (j.map v) κ (j.map A) C ∧ GhJoinedScaleCode Z j v r A Q C

/-- Ordinary (not signed) strict Wadge dominance. -/
def GhAboveNative (w R : N.Domain) (Q : D.Domain) : Prop :=
  D.MemberSubset Q (e.map R) ∧ ∀ A : N.Domain, N.MemberSubset A R →
    WadgeStrict (D:=D) (e.map w) (e.map R) (e.map A) Q

include lo in
theorem gh_joined_triple_image {i u v z : N.Domain} (zr : N.mem z R)
    (t : GhNormTriple W w R i u v z) :
    GhNormTriple Z (e.map w) (e.map R) (e.map i) (e.map u) (e.map v) (e.map z) := by
  have step {r a b} (hr : N.mem r R) (s : GhSplit W w r a b) :
      GhSplit Z (e.map w) (e.map r) (e.map a) (e.map b) := by
    obtain ⟨x,y,_,_,p,q⟩ := gh_ub_common_split W Z e lo.1 ((lo.2 r).mp hr)
    obtain ⟨rfl,rfl⟩ := gh_split_eq W lo.1 p s
    exact q
  obtain ⟨c,cr,d,dr,nc,s,t'⟩ := t
  refine ⟨e.map c,e.mem.mpr cr,e.map d,e.mem.mpr dr,?_,step dr s,step zr t'⟩
  intro n nw
  obtain ⟨k,kw,rfl⟩ := (e.full w n).mp nw
  exact (image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 k i c).mp (nc k kw)

include lo in
theorem gh_joined_projection_back
    (rc : Rcc_d I w R) (yr : N.MemberSubset Y R)
    (scale : GhJoinedExternalScale Z B j (e.map w) (e.map R) (e.map Y) K)
    (inside : ∃ k, e.map k = K) :
    ∃ α, N.IsOrdinal α ∧ GhOrdinaryProjection W w α Y := by
  obtain ⟨k,rfl⟩ := inside
  obtain ⟨_,κ,T,C,ord,space,vec,lim,code⟩ := scale
  have raw : GhJoinedScaleCode W (e.composed j) w R Y k C := by
    intro i u v z g h a b iw uy vy zr t ug vh ia ib
    exact e.mem.symm.trans (code (e.map i) (e.map u) (e.map v) (e.map z) g h a b
      (e.mem.mpr iw) (e.mem.mpr uy) (e.mem.mpr vy) (e.mem.mpr zr)
      (gh_joined_triple_image W Z e lo zr t) ug vh ia ib)
  obtain ⟨α,Q,F,H,oa,prod,words,tr,read⟩ :=
    gh_native_suslin_of_joined_scale W B (e.composed j) lo rc yr ord space vec lim raw
  exact ⟨α,oa,Q,F,H,prod,words,tr,fun z _ => read z⟩

include lo hi in
theorem gh_above_native_of_missing (ad : AD_d P)
    (sub : D.MemberSubset K (e.map R)) (miss : ¬ ∃ k, e.map k = K) :
    GhAboveNative e w R K := by
  refine ⟨sub,?_⟩
  intro A ar
  have no (C) (le : Reduces (M:=D) (e.map w) (e.map R) K (e.map C)) : False := by
    obtain ⟨k,_,eq⟩ := range_of_reduces_to_represented Z W e lo hi sub le
    exact miss ⟨k,eq⟩
  obtain ⟨C,cm⟩ := cm_exists_l (ZF.modelsKP W) R A
  have up : Cm_d (e.map R) (e.map A) (e.map C) := by
    intro x
    constructor
    · intro xc
      obtain ⟨y,yc,rfl⟩ := (e.full C x).mp xc
      exact ⟨e.mem.mpr ((cm y).mp yc).1,fun ya => ((cm y).mp yc).2 (e.mem.mp ya)⟩
    · rintro ⟨xr,na⟩
      obtain ⟨y,yr,rfl⟩ := (e.full R x).mp xr
      exact e.mem.mpr ((cm y).mpr ⟨yr,fun ya => na (e.mem.mpr ya)⟩)
  have rev := cm_symm_l ((image_subset_iff_l e.map e.inj e.full).mpr ar) up
  have cr : D.MemberSubset (e.map C) (e.map R) := fun x h => ((up x).mp h).1
  exact ⟨(unary_wadge_semilinearity_of_ad Z hi ad _ _ _ cr sub rev).resolve_left (no C),no A⟩

include lo hi in
theorem gh_joined_escape (ad : AD_d P) (rc : Rcc_d I w R)
    (yr : N.MemberSubset Y R) (cm : Cm_d R Y U)
    (notBoth : ¬ GhTwoSuslin W w R Y)
    (pos : GhJoinedExternalScale Z B j (e.map w) (e.map R) (e.map Y) K)
    (neg : GhJoinedExternalScale Z B j (e.map w) (e.map R) (e.map U) L) :
    GhAboveNative e w R K ∨ GhAboveNative e w R L := by
  by_cases k : ∃ a, e.map a = K
  · by_cases l : ∃ a, e.map a = L
    · obtain ⟨α,oa,p⟩ := gh_joined_projection_back W Z B e j lo rc yr pos k
      have ur : N.MemberSubset U R := fun x h => ((cm x).mp h).1
      obtain ⟨β,ob,q⟩ := gh_joined_projection_back W Z B e j lo rc ur neg l
      exact (notBoth ⟨yr,U,α,β,cm,oa,p,ob,q⟩).elim
    exact .inr (gh_above_native_of_missing W Z e lo hi ad neg.1 l)
  exact .inl (gh_above_native_of_missing W Z e lo hi ad pos.1 k)

#print axioms gh_joined_triple_image
#print axioms gh_joined_projection_back
#print axioms gh_above_native_of_missing
#print axioms gh_joined_escape
end UltimateL.Intro.RankMarker
