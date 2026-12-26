import UltimateL_WoodinGHInfinitaryPrefix

/-! The small code for the comparison uses a pair of tables of finite
words and a single Boolean row. Neither the real surjection nor the
original continuous map is a parameter of its decoding formula. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l (ZF.modelsKP W)

/-- Use w as a fixed default below δ on inputs with no hit. -/
set_predicate GhBooleanRowValue / ghBooleanRowValue_m (w δ X H L B q x i) in M using Z, Z.1, I :=
  ⟪GhBooleanRowFirst(X,H,L,B,q,x,i) ∨ (Formula.satisfies_extensionalEq_iff_eq(i,w) ∧ ∀ j ∈ δ, ¬ GhBooleanRowHit(X,H,L,B,q,x,j))⟫

set_predicate GhPrefixLess / ghPrefixLess_m (w δ S X H L B q C D x) in M using Z, Z.1, I :=
  ⟪∃ y z, GhPrefixOutput(S,C,x,y) ∧ GhPrefixOutput(S,D,x,z) ∧
    ∃ i ∈ δ, ∃ j ∈ δ, i ∈ j ∧ GhBooleanRowValue(w,δ,X,H,L,B,q,y,i) ∧ GhBooleanRowValue(w,δ,X,H,L,B,q,z,j)⟫

variable {w R δ X H L B q S C D : M.Domain}

theorem gh_infinitary_row_norm (od : M.IsOrdinal δ) (wd : M.mem w δ)
    (hits : ∀ i, M.mem i δ → ∃ x, M.mem x R ∧ GhBooleanRowFirst Z X H L B q x i) :
    ∃ f, M.IsSetFunctionFromTo I f R δ ∧ M.IsSetSurjectiveOnto I f R δ ∧
      ∀ x i, Rd_entry_d x i f ↔ M.mem x R ∧ M.mem i δ ∧ GhBooleanRowValue Z w δ X H L B q x i := by
  classical
  have un {x i j} (hi : M.mem i δ) (hj : M.mem j δ)
      (a : GhBooleanRowValue Z w δ X H L B q x i) (b : GhBooleanRowValue Z w δ X H L B q x j) : i=j := by
    rcases a with ⟨ix,ni⟩|⟨rfl,none⟩ <;> rcases b with ⟨jx,nj⟩|⟨rfl,no⟩
    · rcases od.compare_eq_l Z.1 hi hj with eq|ij|ji
      · exact eq
      · exact (nj i ij ix).elim
      · exact (ni j ji jx).elim
    · exact (no i hi ix).elim
    · exact (none j hj jx).elim
    · rfl
  obtainₛ (point) f,ff,law := ⟪x ∈ R ↦ i ∈ δ | i ∈ δ ∧ GhBooleanRowValue(w,δ,X,H,L,B,q,x,i)⟫ using I
  case unique =>
    intros
    apply un <;> first | assumption | exact And.left (by assumption) | exact And.right (by assumption)
  case total =>
    intro x _
    obtainₛ A,ca := ⟪i ∈ δ | GhBooleanRowHit(X,H,L,B,q,x,i)⟫
    have ex : ∃ i, M.mem i δ ∧ GhBooleanRowValue Z w δ X H L B q x i := by
      by_cases ne : ∃ i, M.mem i A
      · obtain ⟨i,ia,min⟩ := KP.mem_minimal_exists_d K ne
        obtain ⟨hi,hit⟩ := (ca i).mp ia
        exact ⟨i,hi,.inl ⟨hit,fun j ji jx => min j ((ca j).mpr ⟨od.transitive i hi j ji,jx⟩) ji⟩⟩
      · exact ⟨w,wd,.inr ⟨rfl,fun j jd jx => ne ⟨j,(ca j).mpr ⟨jd,jx⟩⟩⟩⟩
    obtain ⟨i,hi,vi⟩ := ex
    exact ⟨i,hi,vi⟩
  refine ⟨f,ff,?_,law⟩
  intro i hi
  obtain ⟨x,xr,p⟩ := hits i hi
  exact ⟨x,xr,(law x i).mpr ⟨xr,hi,.inl p⟩⟩

theorem gh_infinitary_compare {f P A : M.Domain} (real : Baire_d I w R)
    (fs : Fseq_space_d I w w S)
    (law : ∀ x i, Rd_entry_d x i f ↔ M.mem x R ∧ M.mem i δ ∧ GhBooleanRowValue Z w δ X H L B q x i)
    (pack : ∀ u y z, M.mem u R → M.mem y R → M.mem z R → GhSplit Z w u y z →
      (M.mem u P ↔ Below (M:=M) f y z))
    (red : Reduces (M:=M) w R A P) :
    ∃ C D, GhPrefixTable (M:=M) S C ∧ GhPrefixTable (M:=M) S D ∧
      ∀ x, M.mem x R → (M.mem x A ↔ GhPrefixLess Z w δ S X H L B q C D x) := by
  obtain ⟨h,map,reduces⟩ := red
  obtain ⟨C,D,tc,td,out⟩ := gh_prefix_tables_of_split_map Z real fs map
  refine ⟨C,D,tc,td,?_⟩
  intro x xr
  obtain ⟨u,ur,xu⟩ := map.1.2.1 x xr
  obtain ⟨y,z,yr,zr,sp,py,pz⟩ := out x u xu
  refine (reduces x xr u ur xu).trans ((pack u y z ur yr zr sp).trans ?_)
  constructor
  · rintro ⟨i,j,yi,zj,ij⟩
    obtain ⟨_,hi,a⟩ := (law y i).mp yi
    obtain ⟨_,hj,b⟩ := (law z j).mp zj
    exact ⟨y,z,py,pz,i,hi,j,hj,ij,a,b⟩
  · rintro ⟨y',z',py',pz',i,hi,j,hj,ij,a,b⟩
    obtain rfl := gh_prefix_output_unique Z py py'
    obtain rfl := gh_prefix_output_unique Z pz pz'
    exact ⟨i,j,(law y i).mpr ⟨yr,hi,a⟩,(law z j).mpr ⟨zr,hj,b⟩,ij⟩

/-- Absolute readout even in a further inner model which may lack
ambient reals. The two auxiliary reals are reconstructed there. -/
theorem gh_infinitary_compare_iff {w δ S X H L B q C D x : N.Domain}
    (wf : Wf_rel_d X H) (wf' : Wf_rel_d (e.map X) (e.map H)) :
    GhPrefixLess W w δ S X H L B q C D x ↔
    GhPrefixLess Z (e.map w) (e.map δ) (e.map S) (e.map X) (e.map H)
      (e.map L) (e.map B) (e.map q) (e.map C) (e.map D) (e.map x) := by
  have hit := gh_infinitary_hit_iff Z W e (L:=L) (B:=B) (q:=q) wf wf'
  have none (a y : N.Domain) :
      (∀ j, N.mem j a → ¬ GhBooleanRowHit W X H L B q y j) ↔
      (∀ j, M.mem j (e.map a) → ¬ GhBooleanRowHit Z (e.map X) (e.map H) (e.map L) (e.map B) (e.map q) (e.map y) j) := by
    constructor
    · intro h j ja jy
      obtain ⟨i,ia,rfl⟩ := (e.full a j).mp ja
      exact h i ia ((hit y i).mpr jy)
    · exact fun h j ja jy => h _ (e.mem.mpr ja) ((hit y j).mp jy)
  have val (y i : N.Domain) :
      GhBooleanRowValue W w δ X H L B q y i ↔ GhBooleanRowValue Z (e.map w) (e.map δ)
        (e.map X) (e.map H) (e.map L) (e.map B) (e.map q) (e.map y) (e.map i) :=
    or_congr (and_congr (hit y i) (none i y)) (and_congr ⟨congrArg e.map,fun h => e.inj h⟩ (none δ y))
  constructor
  · rintro ⟨y,z,py,pz,i,hi,j,hj,ij,a,b⟩
    exact ⟨_,_,gh_prefix_output_up Z W e py,gh_prefix_output_up Z W e pz,
      _,e.mem.mpr hi,_,e.mem.mpr hj,e.mem.mpr ij,(val y i).mp a,(val z j).mp b⟩
  · rintro ⟨y,z,py,pz,i,hi,j,hj,ij,a,b⟩
    obtain ⟨y',py'⟩ := gh_prefix_output_exists W S C x
    obtain ⟨z',pz'⟩ := gh_prefix_output_exists W S D x
    obtain rfl := gh_prefix_output_unique Z py (gh_prefix_output_up Z W e py')
    obtain rfl := gh_prefix_output_unique Z pz (gh_prefix_output_up Z W e pz')
    obtain ⟨i',hi',rfl⟩ := (e.full δ i).mp hi
    obtain ⟨j',hj',rfl⟩ := (e.full δ j).mp hj
    exact ⟨y',z',py',pz',i',hi',j',hj',e.mem.mp ij,(val y' i').mpr a,(val z' j').mpr b⟩

#print axioms gh_infinitary_row_norm
#print axioms gh_infinitary_compare
#print axioms gh_infinitary_compare_iff
end UltimateL.Intro.RankMarker
