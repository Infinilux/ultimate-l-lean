import UltimateL_WoodinGHRankLift

/-! Every subset of the word space is read by looking for one distinguished bit among the reachable rows. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax
variable {w R θ P I F E D G U L A B p q d κ x y z f g a b s t n i j N : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    {h k : M.Domain → Prop} {l r : M.Domain → M.Domain}
    (index : Fseq_space_d J w w I)
variable {m v u c e o X H T V W : M.Domain} (np : Npair_d J w N)
    (zero : ∀ d, ¬ M.mem d z) (zw : M.mem z w)
variable {α β γ δ ε : M.Domain → M.Domain}
    (coord : GhCoordinates (M := M) w l r)
    (spl : ∀ x, Fn0_d w w x → GhSplit Z w x (l x) (r x))
    (top : GhPointclass Z w R θ (fun _ => True))

variable {η : M.Domain} (ord : M.IsOrdinal η) (rank : M.IsSetFunctionFromTo J F R η)
    (eval : GhResponseTest Z w R θ P)
variable (cmp : GhBinaryTest Z w R θ (GhRankLt (M := M) η F))
variable (onto : ∀ i, M.mem i η → ∃ x, M.mem x R ∧ Rd_entry_d x i F)

variable (bij : M.IsSetBijectionFromTo J H D η) (lifted : GhLiftedRank Z w R η F G)
    (binary : GhBinaryTest Z w R θ (fun p y => Rd_entry_d p y U))
    (coverRows : ∀ A, (∀ i, M.mem i η → ∃ x, M.mem x R ∧ M.mem x A ∧ Rd_entry_d x i G) →
      GhCoverGoal (M := M) R η G U A)
    (ar : M.mem a R) (br : M.mem b R) (ne : a ≠ b)

set_predicate GhMarkedRow / ghMarkedRow_m (w R G U a p i) in M using Z :=
  ⟪∃ y ∈ R, rd_entry0_sat_l(p,y,U) ∧ rd_entry0_sat_l(y,i,G) ∧ ∃ x ∈ R, GhSplit(w,y,x,a)⟫

set_predicate GhProgramChart / ghProgramChart_m (w R D H G U a L) in M using Z :=
  ⟪∀ p B, rd_entry0_sat_l(p,B,L) ↔ p ∈ R ∧ ∀ d, d ∈ B ↔ d ∈ D ∧
      ∃ i, rd_entry0_sat_l(d,i,H) ∧ GhMarkedRow(w,R,G,U,a,p,i)⟫

include Z in
set_option maxHeartbeats 1400000 in
theorem gh_program_chart (w R D H G U a : M.Domain) :
    ∃ L, M.IsSetFunction J L ∧ GhProgramChart Z w R D H G U a L := by
  obtainₛ X,pow := ⟪𝒫(D)⟫
  obtainₛ (point) L,lf,read := ⟪p ∈ R ↦ B ∈ X | ∀ d, d ∈ B ↔ d ∈ D ∧
    ∃ i, rd_entry0_sat_l(d,i,H) ∧ GhMarkedRow(w,R,G,U,a,p,i)⟫ using J
  case value =>
    intro p _
    obtainₛ B,law := ⟪d ∈ D | ∃ i, rd_entry0_sat_l(d,i,H) ∧ GhMarkedRow(w,R,G,U,a,p,i)⟫
    exact ⟨B,(pow B).mpr (fun d h => ((law d).mp h).1),law,fun _ eq =>
      Z.1.eq_of_same_members _ _ fun d => (law d).trans (eq d).symm⟩
  exact ⟨L,lf.1,read⟩

include real lifted coverRows ar br ne in
set_option maxHeartbeats 2200000 in
theorem gh_program_onto_injection (inj : M.IsSetInjectionFromTo J H D η)
    (chart : GhProgramChart Z w R D H G U a L) :
    ∀ S, M.MemberSubset S D → ∃ p, M.mem p R ∧ Rd_entry_d p S L := by
  intro S sub
  obtainₛ A,law := ⟪y ∈ R | ∃ i, rd_entry0_sat_l(y,i,G) ∧
    ∃ x ∈ R, ∃ v ∈ R, GhSplit(w,y,x,v) ∧ ((∃ d ∈ S, rd_entry0_sat_l(d,i,H)) ↔ GhEqual(v,a))⟫
  have total i (it : M.mem i η) : ∃ y, M.mem y R ∧ M.mem y A ∧ Rd_entry_d y i G := by
    obtain ⟨x,xr,xi⟩ := lifted.2.1 i it
    obtain ⟨l,r,coord,spl⟩ := gh_coordinates_split Z real
    have xf := fn0_of_function_l K ((real.2 _).mp xr)
    let u := l x
    let v := r x
    have ur := (real.2 _).mpr (fn0_function_l K (coord.1.2.2 x xf))
    have vr := (real.2 _).mpr (fn0_function_l K (coord.2.1.2.2 x xf))
    have sp := spl x xf
    have ui := (lifted.2.2 x u v xr ur vr sp i).mp xi
    have tag : ∃ c, M.mem c R ∧ ((∃ d, M.mem d S ∧ Rd_entry_d d i H) ↔ c = a) := by
      by_cases h : ∃ d, M.mem d S ∧ Rd_entry_d d i H
      · exact ⟨a,ar,iff_of_true h rfl⟩
      exact ⟨b,br,iff_of_false h (Ne.symm ne)⟩
    obtain ⟨c,cr,val⟩ := tag
    obtain ⟨y,yr,h⟩ := gh_split_pair Z real ur cr
    have yi := (lifted.2.2 y u c yr ur cr h i).mpr ui
    exact ⟨y,yr,(law y).mpr ⟨yr,i,yi,u,ur,c,cr,h,val⟩,yi⟩
  obtain ⟨p,pr,safe,meets⟩ := coverRows A total
  have same y (yr : M.mem y R) (py : Rd_entry_d p y U) i (yi : Rd_entry_d y i G)
      d (di : Rd_entry_d d i H) :
      ∃ x, M.mem x R ∧ ∃ v, M.mem v R ∧ GhSplit Z w y x v ∧ (M.mem d S ↔ v = a) := by
    obtain ⟨_,j,yj,x,xr,v,vr,h,e⟩ := (law y).mp (safe y yr py)
    obtain rfl := lifted.1.1.2 _ _ _ yi yj
    refine ⟨x,xr,v,vr,h,Iff.trans ?_ e⟩
    refine ⟨fun ds => ⟨d,ds,di⟩,?_⟩
    rintro ⟨t,ts,ti⟩
    obtain rfl := inj.2 _ _ _ di ti
    exact ts
  refine ⟨p,pr,(chart p S).mpr ⟨pr,fun d => ⟨fun ds => ?_,?_⟩⟩⟩
  · have dd := sub d ds
    obtain ⟨i,it,di⟩ := inj.1.2.2 d dd
    obtain ⟨y,yr,py,yi⟩ := meets i it
    obtain ⟨x,xr,v,_,h,e⟩ := same y yr py i yi d di
    exact ⟨dd,i,di,y,yr,py,yi,x,xr,e.mp ds ▸ h⟩
  · rintro ⟨_,i,di,y,yr,py,yi,x,_,h⟩
    obtain ⟨u,_,v,_,k,e⟩ := same y yr py i yi d di
    exact e.mpr (gh_split_eq Z real.1 k h).2

include real bij lifted coverRows ar br ne in
theorem gh_program_onto (chart : GhProgramChart Z w R D H G U a L) :
    ∀ S, M.MemberSubset S D → ∃ p, M.mem p R ∧ Rd_entry_d p S L :=
  gh_program_onto_injection Z real lifted coverRows ar br ne bij.1 chart

#print axioms gh_program_chart
#print axioms gh_program_onto
#print axioms gh_program_onto_injection
end UltimateL.Intro.RankMarker
