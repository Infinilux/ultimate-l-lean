import UltimateL_WoodinGHSignedDiagonal

/-! Inside M, recursively produce a strictly increasing Wadge series.
Every successor and limit diagonalises against both signs of every
strict predecessor. A stage uses neither selected reduced maps nor
an enumeration of the predecessors by an external well-order. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhJump / ghJump_m (w R F P d H X) in M using Z, Z.1 :=
  ⟪∀ p, p ∈ X ↔ p ∈ R ∧ ∃ j Y, rd_entry0_sat_l(j,Y,H) ∧ GhSignedSelf(w,R,F,P,d,j,Y,p)⟫

variable {w R θ κ η F P d H i j X Y I : M.Domain}

theorem gh_jump_series (w R F P d : M.Domain) (ko : M.IsOrdinal κ) :
    ∃ H, M.IsRecursiveSequence J (GhJump Z w R F P d) H κ := by
  let φ : BinarySchema 5 := ⟨closedₛ ghJump_m (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 1) .newest⟩
  let ρ : Env M 5 := ⟨fun i => [w,R,F,P,d].get i,fun _ => R⟩
  have read h y : φ.denote ρ h y ↔ GhJump Z w R F P d h y := by
    simp only [schema_eval,φ]
    exact ghJump_sat_l Z _ _ _ _ _ _ _ _
  have total : M.IsClassFunctionOnTransfiniteSequences J (φ.denote ρ) := by
    intro h _
    obtainₛ X,x := ⟪p ∈ R | ∃ j Y, rd_entry0_sat_l(j,Y,h) ∧ GhSignedSelf(w,R,F,P,d,j,Y,p)⟫
    exact ⟨X,(read h X).mpr x,fun B hb =>
      Z.1.eq_of_same_members B X fun z => ((read h B).mp hb z).trans (x z).symm⟩
  obtain ⟨H,h,g⟩ := ZF.recursiveSequence_exists Z J ρ φ total ko
  refine ⟨H,h,fun i it y iy => ?_⟩
  obtain ⟨L,r,m⟩ := g i it y iy
  exact ⟨L,r,(read L y).mp m⟩

variable (seq : M.IsRecursiveSequence J (GhJump Z w R F P d) H κ)

include seq in
theorem gh_jump_read (ik : M.mem i κ) (ix : Rd_entry_d i X H) (p : M.Domain) :
    M.mem p X ↔ M.mem p R ∧
      ∃ j, M.mem j i ∧ ∃ Y, Rd_entry_d j Y H ∧ GhSignedSelf Z w R F P d j Y p := by
  obtain ⟨L,cut,law⟩ := seq.2 i ik X ix
  rw [law p]
  constructor
  · rintro ⟨pr,j,Y,jy,self⟩
    obtain ⟨ji,ry⟩ := (cut.2 j Y).mp jy
    exact ⟨pr,j,ji,Y,ry,self⟩
  · rintro ⟨pr,j,ji,Y,jy,self⟩
    exact ⟨pr,j,Y,(cut.2 j Y).mpr ⟨ji,jy⟩,self⟩

include seq in
set_option maxHeartbeats 1600000 in
theorem gh_jump_strict_of_semilinear (real : Baire_d J w R) (semi : UnaryWadgeSemilinearity w R) (finite : Fseq_space_d J w w I)
    (tags : ∃ e, M.mem d R ∧ M.mem e R ∧ d ≠ e)
    (ff : M.IsSetFunctionFromTo J F R η) (names : ∀ l, M.mem l κ → ∃ a, M.mem a R ∧ Rd_entry_d a l F)
    (resp : GhResponses (M:=M) w R P)
    (ik : M.mem i κ) (ix : Rd_entry_d i X H) (ji : M.mem j i) (jy : Rd_entry_d j Y H) :
    WadgeStrict (D:=M) w R Y X := by
  have jk := seq.1.1.transitive i ik j ji
  have law := gh_jump_read Z seq ik ix
  have xr : M.MemberSubset X R := fun p h => ((law p).mp h).1
  have yr : M.MemberSubset Y R := fun p h => ((gh_jump_read Z seq jk jy p).mp h).1
  apply gh_wadge_strict_of_not_reverse Z real finite semi yr xr
  intro red
  obtain ⟨e,dr,er,ne⟩ := tags
  have signed : ∃ s f, M.mem s R ∧ Map (M:=M) w R f ∧
      ∀ p, M.mem p R → ∀ y, M.mem y R → Rd_entry_d p y f →
        (M.mem p X ↔ (M.mem y Y ↔ s = d)) := by
    rcases (gh_signed_iff_either_reduces Z real finite xr).mp red with ⟨f,mp,m⟩|⟨f,mp,m⟩
    · exact ⟨d,f,dr,mp,fun p pr y yr py => (m p pr y yr py).trans ⟨fun h => ⟨fun _ => rfl,fun _ => h⟩,fun h => h.mpr rfl⟩⟩
    · refine ⟨e,f,er,mp,fun p pr y yr py => (m p pr y yr py).trans ?_⟩
      exact ⟨fun n => ⟨fun h => (n h).elim,fun h => (ne h.symm).elim⟩,
        fun h t => ne (h.mp t).symm⟩
  obtain ⟨s,f,sr,mp,m⟩ := signed
  obtain ⟨a,ar,aj⟩ := names j jk
  obtain ⟨c,cr,run⟩ := resp f mp
  obtain ⟨b,br,cs⟩ := gh_split_pair Z real cr sr
  obtain ⟨p,pr,ab⟩ := gh_split_pair Z real ar br
  have no : ¬ M.mem p X := by
    intro px
    obtain ⟨_,l,_,V,lv,a',_,b',_,ab',al,c',_,s',_,cs',n⟩ := (law p).mp px
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 ab ab'
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 cs cs'
    obtain rfl := ff.1.2 a j l aj al
    obtain rfl := seq.1.2.1.2 j Y V jy lv
    obtain ⟨y,yr',py⟩ := (fn0_function_l K mp.1).2.2 p pr
    exact n ⟨y,yr',(run p y pr yr').mpr py,(m p pr y yr' py).mp px⟩
  apply no
  apply (law p).mpr
  refine ⟨pr,j,ji,Y,jy,a,ar,b,br,ab,aj,c,cr,s,sr,cs,?_⟩
  rintro ⟨y,yr',hit,t⟩
  exact no ((m p pr y yr' ((run p y pr yr').mp hit)).mpr t)

include seq in
theorem gh_jump_strict (real : Baire_d J w R) (ad : AD_d J) (finite : Fseq_space_d J w w I)
    (tags : ∃ e, M.mem d R ∧ M.mem e R ∧ d ≠ e)
    (ff : M.IsSetFunctionFromTo J F R η) (names : ∀ l, M.mem l κ → ∃ a, M.mem a R ∧ Rd_entry_d a l F)
    (resp : GhResponses (M:=M) w R P)
    (ik : M.mem i κ) (ix : Rd_entry_d i X H) (ji : M.mem j i) (jy : Rd_entry_d j Y H) :
    WadgeStrict (D:=M) w R Y X :=
  gh_jump_strict_of_semilinear Z seq real (unary_wadge_semilinearity_of_ad Z real ad)
    finite tags ff names resp ik ix ji jy

#print axioms gh_jump_strict_of_semilinear
#print axioms gh_jump_series
#print axioms gh_jump_strict
end UltimateL.Intro.RankMarker
