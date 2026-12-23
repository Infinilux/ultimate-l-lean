import UltimateL_WoodinGHColumnLevels
import UltimateL_WoodinGHDecoderTask

/-! At the original decoder, either sign of the diagonal suffices.
A minimum-degree solution yields a single limit stage which omits
every solution to that same test. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ κ E A B C Y S D H x f g I : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ) (idx : Kc_index_d J w f g)

include real ad dc th in
theorem gh_original_levels_of_escape (orig : GhOriginalSeed (M := M) R x A S Y)
    (levels : GhLevelUnion Z w R θ κ H) (out : ¬ M.mem H Y) :
    GhLevelUnion Z w R θ κ A := by
  have hr : M.MemberSubset H R := by
    obtain ⟨_,_,law⟩ := levels
    exact fun y yh => ((law y).mp yh).1
  exact gh_level_of_reduction Z real ad dc th levels orig.1
    (gh_original_below_omitted Z real ad orig hr out).1

include real ad dc th in
theorem gh_original_levels_of_signed (orig : GhOriginalSeed (M := M) R x A S Y)
    (dr : M.MemberSubset D R) (out : ¬ M.mem D Y)
    (red : EitherReduces (M := M) w R D H) (levels : GhLevelUnion Z w R θ κ H) :
    GhLevelUnion Z w R θ κ A :=
  gh_original_levels_of_escape Z real ad dc th orig levels
    (fun hy => out (gh_original_closed Z real orig hy dr red))

def GhEitherLevels (w R θ κ D : M.Domain) : Prop :=
  GhLevelUnion Z w R θ κ D ∨ ∃ C, Cm_d R D C ∧ GhLevelUnion Z w R θ κ C

include real ad dc th in
theorem gh_original_levels_of_either (orig : GhOriginalSeed (M := M) R x A S Y)
    (dr : M.MemberSubset D R) (out : ¬ M.mem D Y)
    (side : GhEitherLevels Z w R θ κ D) : GhLevelUnion Z w R θ κ A := by
  rcases side with levels|⟨C,cm,levels⟩
  · exact gh_original_levels_of_escape Z real ad dc th orig levels out
  apply gh_original_levels_of_escape Z real ad dc th orig levels
  intro cy
  have ry := orig.members.2.2
  obtain ⟨_,lim,lev,_⟩ := orig.2.2.2.2.1
  obtain ⟨U,uy,law⟩ := (plain_jensen_limit_rud Z lim lev).exists_l K .diff ry cy ry
  have rev : Cm_d R C D := by
    intro y
    exact ⟨fun yd => ⟨dr y yd,fun yc => ((cm y).mp yc).2 yd⟩,
      fun ⟨yr,h⟩ => Classical.byContradiction fun no => h ((cm y).mpr ⟨yr,no⟩)⟩
  exact out (cm_unique_l Z.1 (show Cm_d R C U from law) rev ▸ uy)

include real ad dc th idx in
theorem gh_original_levels (er : M.MemberSubset E R) (xr : M.mem x R)
    (yes : GhFixedGoal (M := M) x f g E R) (κ : M.Domain) :
    ∃ A S Y D, GhOriginalSeed (M := M) R x A S Y ∧
      GhMarkedDiagonal (M := M) w R f g E D ∧ ¬ M.mem D Y ∧
      (GhEitherLevels Z w R θ κ D ∨ GhEitherLevels Z w R θ κ E →
        GhLevelUnion Z w R θ κ A) ∧
      (¬ GhLevelUnion Z w R θ κ A → ∀ H, GhLevelUnion Z w R θ κ H → M.mem H Y) := by
  obtain ⟨A,S,Y,D,orig,_,diag,out,red,_⟩ := gh_original_strict Z real ad dc idx er xr yes
  refine ⟨A,S,Y,D,orig,diag,out,?_,fun no H lev =>
    Classical.byContradiction fun miss => no (gh_original_levels_of_escape Z real ad dc th orig lev miss)⟩
  rintro (side|side)
  · exact gh_original_levels_of_either Z real ad dc th orig diag.1 out side
  exact gh_original_levels_of_either Z real ad dc th orig er
    (fun ey => out (gh_original_closed Z real orig ey diag.1 (.inl red))) side

/-- The catalogue may be chosen after seeing the diagonal. Its members
need only be presented when actually used. -/
def GhCatalogueHits (w R θ κ D : M.Domain) : Prop :=
  ∃ B C, M.CardinalLessOrEqual J B κ ∧ M.CardinalLessOrEqual J C κ ∧
    ∀ y, M.mem y D → M.mem y C ∨
      ∃ U, M.mem U B ∧ M.MemberSubset U D ∧ GhPresented Z w R θ U ∧ M.mem y U

include real ad dc th idx in
theorem gh_original_of_diagonal_catalogue (er : M.MemberSubset E R) (xr : M.mem x R)
    (yes : GhFixedGoal (M := M) x f g E R)
    (hit : ∃ D, GhMarkedDiagonal (M := M) w R f g E D ∧
      (GhCatalogueHits Z w R θ κ D ∨ ∃ C, Cm_d R D C ∧ GhCatalogueHits Z w R θ κ C)) :
    ∃ A S Y, GhOriginalSeed (M := M) R x A S Y ∧ GhLevelUnion Z w R θ κ A := by
  obtain ⟨D,diag,hits⟩ := hit
  obtain ⟨A,S,Y,orig,cols⟩ := gh_original_columns Z real dc idx er xr yes
  have out := gh_diagonal_outside Z real idx orig cols diag
  refine ⟨A,S,Y,orig,gh_original_levels_of_either Z real ad dc th orig diag.1 out ?_⟩
  rcases hits with ⟨_,_,size,exc,h⟩|⟨C,cm,_,_,size,exc,h⟩
  · exact .inl (gh_levels_of_catalogue Z real ad dc th diag.1 size exc h)
  exact .inr ⟨C,cm,gh_levels_of_catalogue Z real ad dc th
    (fun y yc => ((cm y).mp yc).1) size exc h⟩

/- The one-sided hypothesis is on the signed degree of D. In particular,
D itself need not be presented if it is a first omitted degree. -/
include real dc idx in
theorem gh_original_presented_below_first (er : M.MemberSubset E R) (xr : M.mem x R)
    (yes : GhFixedGoal (M := M) x f g E R)
    (diag : GhMarkedDiagonal (M := M) w R f g E D)
    (bound : ∀ B, M.MemberSubset B R → ¬ GhPresented Z w R θ B →
      EitherReduces (M := M) w R D B) :
    ∃ A S Y, GhOriginalSeed (M := M) R x A S Y ∧ GhPresented Z w R θ A := by
  obtain ⟨A,S,Y,orig,cols⟩ := gh_original_columns Z real dc idx er xr yes
  have out := gh_diagonal_outside Z real idx orig cols diag
  exact ⟨A,S,Y,orig,Classical.byContradiction fun miss =>
    out (gh_original_closed Z real orig orig.members.1 diag.1 (bound A orig.1 miss))⟩

include real ad dc th idx in
theorem gh_original_seed_of_levels (er : M.MemberSubset E R) (xr : M.mem x R)
    (yes : GhFixedGoal (M := M) x f g E R) (levels : GhLevelUnion Z w R θ κ E) :
    ∃ A S Y, GhOriginalSeed (M := M) R x A S Y ∧ GhLevelUnion Z w R θ κ A := by
  obtain ⟨A,S,Y,_,orig,_,_,pass,_⟩ := gh_original_levels Z real ad dc th idx er xr yes κ
  exact ⟨A,S,Y,orig,pass (.inr (.inl levels))⟩

include Z in
theorem gh_least_real_solution {k} (q : Rt_form_m k) (v : Fin k → M.Domain)
    (mn : GhDegreeMinimum Z R I)
    (start : ∃ E, M.MemberSubset E R ∧ Rt_truth_d E R q v) :
    ∃ E, M.MemberSubset E R ∧ Rt_truth_d E R q v ∧
      ∀ H, M.MemberSubset H R → Rt_truth_d H R q v → GhSignedReducible Z R I E H := by
  obtainₛ P,pow := ⟪𝒫(R)⟫
  let t : Fin k → Term (k+2) := fun i => .bound i.succ.succ
  let φ : UnarySchema (k+1) := ⟨closedₛ[rt_lower_closed_l q .newest (.bound 1) t rfl rfl
    (fun _ => rfl)] rt_lower_m q .newest (.bound 1) t⟩
  let ρ : Env M (k+1) := ⟨Fin.cases R v,fun _ => R⟩
  obtain ⟨T,law⟩ := ZF.separates_l Z φ ρ P
  have eq H : M.mem H T ↔ M.MemberSubset H R ∧ Rt_truth_d H R q v := by
    refine (law H).trans (and_congr (pow H) ?_)
    simp only [φ,schema_eval,rt_lower_sat_l Z.1]
    exact Iff.of_eq (congrArg (Rt_truth_d H R q) (funext fun _ => rfl))
  obtain ⟨D,dr,sol⟩ := start
  obtain ⟨E,et,least⟩ := mn T (fun H ht => ((eq H).mp ht).1) ⟨D,(eq D).mpr ⟨dr,sol⟩⟩
  exact ⟨E,((eq E).mp et).1,((eq E).mp et).2,fun H hr pass =>
    least H ((eq H).mpr ⟨hr,pass⟩)⟩

include real ad dc idx in
theorem gh_least_original (xr : M.mem x R) (space : Fseq_space_d J w w I)
    (mn : GhDegreeMinimum Z R I)
    (start : ∃ E, M.MemberSubset E R ∧ GhFixedGoal (M := M) x f g E R) :
    ∃ E A S Y D, M.MemberSubset E R ∧ GhFixedGoal (M := M) x f g E R ∧
      GhOriginalSeed (M := M) R x A S Y ∧ GhReadsColumns (M := M) w R f g E Y ∧
      GhMarkedDiagonal (M := M) w R f g E D ∧ ¬ M.mem D Y ∧
      Reduces (M := M) w R A D ∧ ¬ EitherReduces (M := M) w R D A ∧
      ∀ H, M.MemberSubset H R → GhFixedGoal (M := M) x f g H R →
        EitherReduces (M := M) w R E H ∧ ¬ M.mem H Y := by
  obtain ⟨E,er,yes,least⟩ := gh_least_real_solution Z (ghTraceReal decode decode_closed)
    (fun i => [x,f,g].get i) mn start
  obtain ⟨A,S,Y,D,orig,cols,diag,out,red,low,strict,_⟩ :=
    gh_original_strict Z real ad dc idx er xr yes
  refine ⟨E,A,S,Y,D,er,yes,orig,cols,diag,out,low,strict,?_⟩
  intro H hr hit
  have le := (gh_signed_iff_either_reduces Z real space er).mp (least H hr hit)
  exact ⟨le,fun hy => out (gh_original_closed Z real orig hy diag.1
    (either_reduces_trans Z real (.inl red) le))⟩

/-- Every catalogue of size at most κ misses more than κ points,
even when one retains only its presented subsets of H. -/
def GhLargeGaps (w R θ κ H : M.Domain) : Prop :=
  ∀ B, M.CardinalLessOrEqual J B κ →
    ∃ T, M.MemberSubset T H ∧ ¬ M.CardinalLessOrEqual J T κ ∧
      ∀ U, M.mem U B → M.MemberSubset U H → GhPresented Z w R θ U →
        ∀ y, M.mem y T → ¬ M.mem y U

def GhOriginalCases (w R θ A Y : M.Domain) : Prop :=
  ((∀ η, M.IsOrdinal η → GhUnionClosed Z w R θ η) ∧
    (GhPresented Z w R θ A ∨ ∀ H, M.MemberSubset H R → ¬ M.mem H Y →
      ∀ p T, LocalCover.Small Z T → ∃ y, M.mem y H ∧ ¬ M.mem y T ∧
        ∀ U, M.MemberSubset U H → GhPresented Z w R θ U → Ob_d p U → ¬ M.mem y U)) ∨
  ∃ κ, M.mem κ θ ∧ (∀ i, M.mem i κ → GhUnionClosed Z w R θ i) ∧
    ¬ GhUnionClosed Z w R θ κ ∧
    ((∃ W, (∀ i, M.mem i κ → ∀ T, GhIndexCell (M := M) R W i T → GhPresented Z w R θ T) ∧
       GhIndexUnion (M := M) R W κ A ∧ GhConcreteVote Z w R θ κ W A) ∨
      (¬ GhLevelUnion Z w R θ κ A ∧
        (∀ H, GhLevelUnion Z w R θ κ H → M.mem H Y) ∧
        ∀ H, M.MemberSubset H R → ¬ M.mem H Y → GhLargeGaps Z w R θ κ H))

include real ad dc th in
set_option maxHeartbeats 1500000 in
theorem gh_original_cases (orig : GhOriginalSeed (M := M) R x A S Y) :
    GhOriginalCases Z w R θ A Y := by
  by_cases fail : ∃ η, M.IsOrdinal η ∧ ¬ GhUnionClosed Z w R θ η
  · obtain ⟨_,ord,no⟩ := fail
    obtain ⟨κ,ok,_,bad,small⟩ := gh_first_union Z ord no
    refine .inr ⟨κ,(gh_exit_package Z real ad dc th ok small bad).2.1,small,bad,?_⟩
    by_cases levels : GhLevelUnion Z w R θ κ A
    · obtain ⟨W,each,law⟩ := levels
      exact .inl ⟨W,each,law,gh_concrete_vote Z real ad dc th ok small bad each law⟩
    have capture H (h : GhLevelUnion Z w R θ κ H) : M.mem H Y :=
      Classical.byContradiction fun out =>
        levels (gh_original_levels_of_escape Z real ad dc th orig h out)
    exact .inr ⟨levels,capture,fun H hr out _ size =>
      gh_large_remainder Z real ad dc th hr (fun h => out (capture H h)) size⟩
  have all η (ord : M.IsOrdinal η) : GhUnionClosed Z w R θ η :=
    Classical.byContradiction fun no => fail ⟨η,ord,no⟩
  refine .inl ⟨all,?_⟩
  by_cases pres : GhPresented Z w R θ A
  · exact .inl pres
  right
  intro H hr out p T sm
  apply Classical.byContradiction
  intro no
  have hits y (yh : M.mem y H) (nt : ¬ M.mem y T) :
      ∃ U, M.MemberSubset U H ∧ GhPresented Z w R θ U ∧ Ob_d p U ∧ M.mem y U :=
    Classical.byContradiction fun miss =>
      no ⟨y,yh,nt,fun U sub good od yu => miss ⟨U,sub,good,od,yu⟩⟩
  obtain ⟨η,lt,levels⟩ := gh_levels_modulo_small Z real ad dc th hr sm hits
  obtain ⟨W,each,law⟩ := gh_original_levels_of_escape Z real ad dc th orig levels out
  exact pres (all η (th.1.mem lt) W each A law)

/-- A necessary configuration for failure in the relative model.
The index and the ordinal decoder here are the actual ones. -/
def GhOriginalBarrier : Prop :=
  ∃ (M : Structure.{0}) (Z : M.Models ZF) (w R θ I x f g E A S Y D : M.Domain),
    let J₀ := kp_pair_l (ZF.modelsKP Z)
    Baire_d J₀ w R ∧ AD_d J₀ ∧ Dc_d J₀ w ∧ Theta J₀ R θ ∧
    Fseq_space_d J₀ w w I ∧ GhDegreeMinimum Z R I ∧ Kc_index_d J₀ w f g ∧
    M.mem x R ∧ Od_d x ∧ Od_d f ∧ Od_d g ∧
    M.MemberSubset E R ∧ GhFixedGoal (M := M) x f g E R ∧
    ¬ GhDecoderWitness Z w R θ (fun i => [x,f,g].get i) ∧
    GhOriginalSeed (M := M) R x A S Y ∧ GhReadsColumns (M := M) w R f g E Y ∧
    GhMarkedDiagonal (M := M) w R f g E D ∧ ¬ M.mem D Y ∧
    Reduces (M := M) w R A D ∧ ¬ EitherReduces (M := M) w R D A ∧
    (∀ H, M.MemberSubset H R → GhFixedGoal (M := M) x f g H R →
      EitherReduces (M := M) w R E H ∧ ¬ M.mem H Y) ∧
    GhOriginalCases Z w R θ A Y

set_option maxHeartbeats 2000000 in
theorem gh_original_barrier_of_tests (gap : GhUnpresentedTests) : GhOriginalBarrier := by
  obtain ⟨V,C,cnt,tr,u,_,_,_,A,S,real,top,ag,t,d,k,_,_,_,v,r,P,low,read,_,ne,up,θ,th,tests⟩ := gap
  let B := la_model_zf_l S (ZFC.models_zf_l C) t.transitive
  let U := t.real (ZFC.models_zf_l C)
  let HZ := ZFC.models_zf_l (hod_zfc B)
  obtain ⟨sub,ub⟩ := (top A).mp ag
  have ad := gh_trace_ad V C cnt u.woodins tr real sub ub t
  have dc := gh_relative_dc C real sub t _ up.1
  obtain ⟨x,xp⟩ := ne
  obtain ⟨f,g,idx⟩ := kc_index_exists_l (ZFC.models_zf_l k) low.1
  obtain ⟨start,miss⟩ := tests x xp f g idx
  have lower := cut_baire_up HZ d (ZFC.models_zf_l k) low
  let i := ghHodIncl B
  have xr := real_image B i.inj i.full HZ lower up (x := x.val) ((read x).mp xp).1
  have mid := idx.image_l (ZFC.models_zf_l k) HZ Subtype.val
    (fun _ _ h => Subtype.ext h) (rank_inclusion (v_transitive_l (kp_pair_l (ZF.modelsKP HZ)) d.rank) d.ne) low.1
  have index := mid.image_l HZ B i.map i.inj i.full lower.1
  obtain ⟨I,space⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP B)) B up.1 v.val.val
  have mn := gh_minimum_in_of_trace C cnt u.woodins tr real sub ub t _ I up space
  obtain ⟨E,a,s,Y,D,er,yes,orig,cols,diag,out,le,strict,least⟩ :=
    gh_least_original B up ad dc index xr space mn start
  exact ⟨_,B,v.val.val,U,θ,I,x.val.val,f.val.val,g.val.val,E,a,s,Y,D,up,ad,dc,th,space,mn,
    index,xr,hod_od_l x.val.property,hod_od_l f.val.property,hod_od_l g.val.property,er,yes,
    fun ⟨φ,cl,H,pass,pres⟩ => miss φ cl H pass pres,orig,cols,diag,out,le,strict,least,
    gh_original_cases B up ad dc th orig⟩

theorem gh_separation_of_no_original_barrier (no : ¬ GhOriginalBarrier) :
    Derives ultimateZFC (negative traceSentence) :=
  gh_separation_of_no_unpresented_tests (fun gap => no (gh_original_barrier_of_tests gap))

#print axioms gh_original_levels_of_escape
#print axioms gh_original_levels_of_signed
#print axioms gh_original_levels_of_either
#print axioms gh_original_levels
#print axioms gh_original_of_diagonal_catalogue
#print axioms gh_original_presented_below_first
#print axioms gh_original_seed_of_levels
#print axioms gh_least_real_solution
#print axioms gh_least_original
#print axioms gh_original_cases
#print axioms gh_original_barrier_of_tests
#print axioms gh_separation_of_no_original_barrier
end UltimateL.Intro.RankMarker
