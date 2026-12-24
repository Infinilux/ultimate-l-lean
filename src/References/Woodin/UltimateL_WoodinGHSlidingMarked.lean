import UltimateL_WoodinGHSlidingActual
import UltimateL_WoodinGHSlidingBlock
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

variable {R W η F G H P O L' x y p u r q c l : M.Domain}

variable {f g : M.Domain}

set_predicate GhSlideAt / ghSlideAt_m (w R f g z Q a y) in M :=
  ⟪∃ i ∈ w, ∃ F, rd_entry0_sat_l(i,F,Q) ∧ GhSlidePartial(w,R,f,g,z,i,F,a,y)⟫

include Z in
set_option maxHeartbeats 840000 in
/-- Literal anchors are unchanged. The second channel reads a stage
number from an independent real, then uses the old chart at that stage. -/
theorem gh_sliding_marked
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (zw : M.mem z w)
    (all : M.MemberSubset R H) (names : GhSlideNames Z w R U H Q) :
    ∃ D, M.IsSetFunctionFromTo J D R H ∧ M.IsSetSurjectiveOnto J D R H ∧
      GhLiteralAnchors (M:=M) w R f g D ∧
      ∀ a y, Rd_entry_d a y D ↔ M.mem a R ∧ GhSlideAt w R f g z Q a y := by
  have ne := gh_index_distinct Z real.1 idx
  have rf t (tr : M.mem t R) := fn0_of_function_l K ((real.2 t).mp tr)
  have fr t (tf : Fn0_d w w t) := (real.2 t).mpr (fn0_function_l K tf)
  obtain ⟨G,_,zg⟩ := names.1.2.2 z zw
  have oneAt a (ar : M.mem a R) :
      ∃ y, M.mem y H ∧ GhSlideAt w R f g z Q a y ∧
      ∀ t, GhSlideAt w R f g z Q a t → y = t := by
    by_cases fst : ∃ r, M.mem r R ∧ GhCodePair w f g r f a
    · obtain ⟨r,rr,ra⟩ := fst
      refine ⟨r,all r rr,⟨z,zw,G,zg,(gh_sliding_partial_iff Z ..).mpr (.inl ⟨rr,ra⟩)⟩,?_⟩
      rintro t ⟨i,_,F,_,part⟩
      rcases (gh_sliding_partial_iff Z ..).mp part with ⟨tr,ta⟩|⟨p,pr,pa,_⟩|⟨no,_⟩
      · exact (gh_codePair_inj Z idx (rf r rr) idx.fst (rf t tr) idx.fst ra ta).1
      · exact (ne (gh_codePair_inj Z idx (rf r rr) idx.fst (rf p pr) idx.snd ra pa).2).elim
      · exact (no ⟨r,rr,ra⟩).elim
    by_cases snd : ∃ p, M.mem p R ∧ GhCodePair w f g p g a
    · obtain ⟨p,pr,pa⟩ := snd
      obtain ⟨u,b,uf,bf,ub⟩ := gh_unpair_real Z idx (rf p pr)
      obtain ⟨i,iw,zi⟩ := uf.2.1 z zw
      obtain ⟨F,_,ig⟩ := names.1.2.2 i iw
      obtain ⟨T,_,ff,_⟩ := names.2.1 i F ig
      obtain ⟨y,_,by'⟩ := ff.2.2 b (fr b bf)
      have yh := (names.2.2 y).mpr ⟨i,iw,F,ig,b,fr b bf,by'⟩
      refine ⟨y,yh,⟨i,iw,F,ig,(gh_sliding_partial_iff Z ..).mpr
        (.inr (.inl ⟨p,pr,pa,u,fr u uf,b,fr b bf,ub,zi,by'⟩))⟩,?_⟩
      rintro t ⟨j,_,V,jv,part⟩
      rcases (gh_sliding_partial_iff Z ..).mp part with ⟨tr,ta⟩|⟨p',pr',pa',v,vr,c,cr,vc,zj,ct⟩|⟨_,no,_⟩
      · exact (fst ⟨t,tr,ta⟩).elim
      · obtain ⟨rfl,_⟩ := gh_codePair_inj Z idx (rf p pr) idx.snd (rf p' pr') idx.snd pa pa'
        obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx uf bf (rf v vr) (rf c cr) ub vc
        obtain rfl := (fn0_function_l K uf).1.2 z i j zi zj
        obtain rfl := names.1.1.2 i F V ig jv
        exact ff.1.2 b y t by' ct
      · exact (no ⟨p,pr,pa⟩).elim
    refine ⟨f,all f (fr f idx.fst),⟨z,zw,G,zg,
      (gh_sliding_partial_iff Z ..).mpr (.inr (.inr ⟨fst,snd,rfl⟩))⟩,?_⟩
    rintro t ⟨i,_,F,_,part⟩
    rcases (gh_sliding_partial_iff Z ..).mp part with ⟨tr,ta⟩|⟨p,pr,pa,_⟩|⟨_,_,eq⟩
    · exact (fst ⟨t,tr,ta⟩).elim
    · exact (snd ⟨p,pr,pa⟩).elim
    · exact eq.symm
  obtainₛ (point) D,fn,read := ⟪a ∈ R ↦ y ∈ H | GhSlideAt(w,R,f,g,z,Q,a,y)⟫ using J
  case unique =>
    intro a ar y t ay at'
    obtain ⟨r,_,_,uniq⟩ := oneAt a ar
    exact (uniq y ay).symm.trans (uniq t at')
  case bound =>
    intro a y ar ay
    obtain ⟨r,rh,_,uniq⟩ := oneAt a ar
    exact uniq y ay ▸ rh
  refine ⟨D,fn,?_,?_,read⟩
  · intro y yh
    obtain ⟨i,iw,F,ig,b,br,by'⟩ := (names.2.2 y).mp yh
    obtain ⟨u,uf,ac⟩ := ZF.exists_constantFunction Z J (source := w) iw
    have ur := (real.2 u).mpr uf
    obtain ⟨p,ub⟩ := gh_codePair_exists Z real.1 idx (rf u ur) (rf b br)
    obtain ⟨a,pa⟩ := gh_codePair_exists Z real.1 idx ub.1 idx.snd
    have ar := fr a pa.1
    exact ⟨a,ar,(read a y).mpr ⟨ar,i,iw,F,ig,(gh_sliding_partial_iff Z ..).mpr
      (.inr (.inl ⟨p,fr p ub.1,pa,u,ur,b,br,ub,(ac z i).mpr ⟨zw,rfl⟩,by'⟩))⟩⟩
  · intro y a yr ya
    exact (read a y).mpr ⟨fr a ya.1,z,zw,G,zg,
      (gh_sliding_partial_iff Z ..).mpr (.inl ⟨yr,ya⟩)⟩

#print axioms gh_sliding_marked
end UltimateL.Intro.RankMarker
