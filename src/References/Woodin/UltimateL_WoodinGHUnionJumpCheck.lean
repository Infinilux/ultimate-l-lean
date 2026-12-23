import UltimateL_WoodinGHUnionJumpRun

/-! Internal induction on the rank of a jump verifies the finite program, including negative signs. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R X Y T L V A B C D E F G H P Q S a b c d e f g h i j k l m n o p q r s t u v x y z
  a' b' c' x' y' u' v' z' : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (idx : Kc_index_d J w f g)

variable {U W I Ω θ : M.Domain}

variable (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
variable (un : GhSCSUniverse Z w R f g U)

variable {κ δ η ν ξ α β γ ε : M.Domain}

variable {N O ρ σ τ V' T' P' L' i' j' : M.Domain}

variable (seq : M.IsRecursiveSequence J (GhJump Z w R F P d) H κ)
    (ff : M.IsSetFunctionFromTo J F R κ) (total : GhTotalResponses (M:=M) R P)
    (dr : M.mem d R) (er : M.mem e R) (ne : d ≠ e)
    (mach : GhUnionJumpRun Z w R κ F P d D)

set_predicate GhUnionJumpCorrect / ghUnionJumpCorrect_m (w R F d D i X) in M using Z, Z.1 :=
  ⟪∀ v ∈ R, ∀ b ∈ R, ∀ a ∈ R, ∀ p ∈ R, GhTagPair(w,R,b,v,a,p) →
    rd_entry0_sat_l(a,i,F) → (rd_entry0_sat_l(v,d,D) ↔ (p ∈ X ↔ GhEqual(b,d)))⟫

theorem gh_union_bit_iff (b s h : Prop) : (h ↔ ¬ (b ↔ s)) ↔ (¬ (h ↔ s) ↔ b) := by
  by_cases u : b <;> by_cases v : s <;> simp [u,v]

include real seq ff in
theorem gh_union_jump_input (ik : M.mem i κ) (ix : Rd_entry_d i X H)
    (word : GhTagPair Z w R h p c s) (hj : Rd_entry_d h j F) (hit : M.mem p X) :
    M.mem j i ∧ ∃ Y, Rd_entry_d j Y H ∧
      ¬ ∃ y, M.mem y R ∧ GhRun (M:=M) P c p y ∧ (M.mem y Y ↔ s=d) := by
  obtain ⟨_,k,ki,Y,ky,h',_,b,_,sp,hk,c',_,s',_,cs,no⟩ := (gh_jump_read Z seq ik ix p).mp hit
  obtain ⟨b',_,sp',cs'⟩ := word
  obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 sp' sp
  obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 cs' cs
  obtain rfl := ff.1.2 _ _ _ hj hk
  exact ⟨ki,Y,ky,no⟩

include real seq ff total dr er ne mach in
set_option maxHeartbeats 4200000 in
theorem gh_union_jump_correct (ik : M.mem i κ) (ix : Rd_entry_d i X H) :
    GhUnionJumpCorrect Z w R F d D i X := by
  apply Classical.byContradiction
  intro fail
  obtainₛ I,read := ⟪k ∈ κ | ∃ Y, rd_entry0_sat_l(k,Y,H) ∧ ¬ GhUnionJumpCorrect(w,R,F,d,D,k,Y)⟫
  obtain ⟨k,ki,min⟩ := KP.mem_minimal_exists_d K ⟨i,(read i).mpr ⟨ik,X,ix,fail⟩⟩
  obtain ⟨kk,A,ka,no⟩ := (read k).mp ki
  apply no
  intro v vr b _ a _ p pr state ak
  obtain ⟨l,r,co,spl⟩ := gh_coordinates_split Z real
  have rr {u} (h : Fn0_d w w u) := (real.2 u).mpr (fn0_function_l K h)
  obtain ⟨h,hr,c,cr,s,sr,word⟩ :
      ∃ h, M.mem h R ∧ ∃ c, M.mem c R ∧ ∃ s, M.mem s R ∧ GhTagPair Z w R h p c s := by
    have pf := fn0_of_function_l K ((real.2 _).mp pr)
    have rf := co.2.1.2.2 p pf
    exact ⟨_,rr (co.1.2.2 _ pf),_,rr (co.1.2.2 _ rf),_,rr (co.2.1.2.2 _ rf),
      _,rr rf,spl _ pf,spl _ rf⟩
  obtain ⟨j,jk,hj⟩ := ff.2.2 h hr
  have lt := gh_union_less_iff Z ff hj ak
  have input := gh_union_jump_input Z real seq ff kk ka word hj
  apply (mach v b a p h c s vr state word).trans
  by_cases low : M.mem j k
  · obtain ⟨B,jb⟩ := (seq.1.2.2 j).mp jk
    have ih : GhUnionJumpCorrect Z w R F d D j B := Classical.byContradiction fun bad =>
      min j ((read _).mpr ⟨jk,B,jb,bad⟩) low
    obtain ⟨y,yr,run,unique⟩ := total c cr p pr
    have yes : M.mem p A ↔ ¬ (M.mem y B ↔ s=d) := by
      constructor
      · intro pa
        obtain ⟨_,C,jc,avoid⟩ := input pa
        obtain rfl := seq.1.2.1.2 _ _ _ jb jc
        exact fun u => avoid ⟨y,yr,run,u⟩
      intro av
      obtain ⟨q,qr,sp,cs⟩ := word
      apply (gh_jump_read Z seq kk ka p).mpr
      refine ⟨pr,j,low,B,jb,h,hr,q,qr,sp,hj,c,cr,s,sr,cs,?_⟩
      rintro ⟨z,zr,rz,t⟩
      exact av ((unique z zr rz).symm ▸ t)
    refine Iff.trans ?_ ((gh_union_bit_iff (b=d) (s=d) (M.mem y B)).trans (by rw [yes]; exact Iff.rfl))
    constructor
    · rintro (stop|⟨_,y',yr',run',o,or',flip,t,tr,st,done⟩)
      · exact (stop.1 (lt.mpr low)).elim
      obtain rfl := unique _ yr' run'
      exact ((ih t tr o or' h hr y yr st hj).mp done).trans flip
    intro next
    obtain ⟨o,or',flip⟩ : ∃ o, M.mem o R ∧ (o=d ↔ ¬ (b=d ↔ s=d)) := by
      by_cases same : b=d ↔ s=d
      · exact ⟨e,er,iff_of_false (Ne.symm ne) (fun n => n same)⟩
      exact ⟨d,dr,iff_of_true rfl same⟩
    obtain ⟨t,tr,st⟩ := gh_tag_pair Z real or' hr yr
    exact .inr ⟨lt.mpr low,y,yr,run,o,or',flip,t,tr,st,
      (ih t tr o or' h hr y yr st hj).mpr (next.trans flip.symm)⟩
  have absent : ¬ M.mem p A := fun pa => low (input pa).1
  have high := fun h => low (lt.mp h)
  constructor
  · rintro (stop|go)
    · exact iff_of_false absent stop.2
    exact (high go.1).elim
  exact fun h => .inl ⟨high,fun eq => absent (h.mpr eq)⟩

#print axioms gh_union_bit_iff
#print axioms gh_union_jump_input
#print axioms gh_union_jump_correct
end UltimateL.Intro.RankMarker
