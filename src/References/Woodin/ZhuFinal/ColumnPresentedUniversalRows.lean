import UltimateL_WoodinGHRankRow
import ColumnRelativeHFPointclass
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.RelativeDegree UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w R θ η F : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I) (dc : Dc_d I w) (th : Theta I R θ)

/- A *single* actual onto code of P(η), read on the given norm's original names;
the real code of the target set is an input, not a pinned fixed parameter. -/
include real ad dc th in
set_option maxHeartbeats 3000000 in
theorem vp_presented_universal_rows (ord : M.IsOrdinal η)
    (fn : M.IsSetFunctionFromTo I F R η)
    (onto : M.IsSetSurjectiveOnto I F R η)
    (cmp : GhBinaryTest Z w R θ (GhRankLt (M:=M) η F)) :
    ∃ X L, M.IsPowerSetOf X η ∧ M.IsSetFunctionFromTo I L R X ∧
      M.IsSetSurjectiveOnto I L R X ∧
      GhBinaryTest Z w R θ (fun p x => ∃ B i, Rd_entry_d p B L ∧ Rd_entry_d x i F ∧ M.mem i B) := by
  obtain ⟨l,r,co,spl⟩ := gh_coordinates_split Z real
  obtain ⟨G,lift⟩ := gh_rank_lift Z real co spl fn onto
  obtain ⟨U,op,cover⟩ := gh_pc_coding Z real ad dc th ord lift.1
    (gh_pc_lifted_rank Z real co spl @cmp lift) lift.2.1
  obtain ⟨a,b,_,_,tags⟩ := gh_tags Z real
  obtainₛ (point) H,hf,idlaw := ⟪i ∈ η ↦ j ∈ η | GhEqual(j,i)⟫ using I
  case value => exact fun i hi => ⟨i,hi,rfl,fun _ h => h.symm⟩
  have inj : M.IsSetInjectionFromTo I H η η := ⟨hf,fun i j v h k =>
    ((idlaw _ _).mp h).2.symm.trans ((idlaw _ _).mp k).2⟩
  obtain ⟨L,lf,chart⟩ := gh_program_chart Z w R η H G U a
  obtainₛ X,pow := ⟪𝒫(η)⟫
  have funL : M.IsSetFunctionFromTo I L R X := by
    refine ⟨lf,?_,?_⟩
    · intro p
      constructor
      · intro pr
        obtainₛ B,law := ⟪i ∈ η | GhMarkedRow(w,R,G,U,a,p,i)⟫
        exact ⟨B,(chart p B).mpr ⟨pr,fun i=>
          (law i).trans ⟨fun ⟨ih,m⟩=>⟨ih,i,(idlaw _ _).mpr ⟨ih,rfl⟩,m⟩,
          fun ⟨ih,j,ij,m⟩=>⟨ih,((idlaw _ _).mp ij).2 ▸ m⟩⟩⟩⟩
      · rintro ⟨B,pB⟩
        exact ((chart _ _).mp pB).1
    · intro p pr
      obtainₛ B,law := ⟪i ∈ η | GhMarkedRow(w,R,G,U,a,p,i)⟫
      exact ⟨B,(pow B).mpr (fun i ib=>((law i).mp ib).1),(chart p B).mpr ⟨pr,fun i=>
        (law i).trans ⟨fun ⟨ih,m⟩=>⟨ih,i,(idlaw _ _).mpr ⟨ih,rfl⟩,m⟩,
        fun ⟨ih,j,ij,m⟩=>⟨ih,((idlaw _ _).mp ij).2 ▸ m⟩⟩⟩⟩
  have ontoL : M.IsSetSurjectiveOnto I L R X := fun B bx=>gh_program_onto_injection Z real lift cover tags.ar tags.br tags.ab inj chart B ((pow B).mp bx)
  refine ⟨X,L,pow,funL,ontoL,?_⟩
  let body p x := ∃ y, M.mem y R ∧ Rd_entry_d p y U ∧
    (¬ GhRankLt (M:=M) η F (l y) x ∧ ¬ GhRankLt (M:=M) η F x (l y)) ∧ r y = a
  have pc : GhBinaryTest Z w R θ body := by
    intro pp xx pn xn
    apply gh_pc_ex Z real ad dc th co (body := fun t y => Rd_entry_d (pp t) y U ∧
      (¬ GhRankLt (M:=M) η F (l y) (xx t) ∧ ¬ GhRankLt (M:=M) η F (xx t) (l y)) ∧ r y=a)
    have px := gh_real_comp Z real pn co.1
    have nx := gh_real_comp Z real xn co.1
    have yy := gh_real_comp Z real co.1 co.2.1
    exact gh_pc_and Z real ad dc th (op px co.2.1)
      (gh_pc_and Z real ad dc th (gh_pc_and Z real ad dc th (gh_pc_not Z real ad dc th (cmp yy nx))
        (gh_pc_not Z real ad dc th (cmp nx yy))) (gh_pc_const Z real ad dc th
        (gh_pc_unconditional_top Z real ad dc th) (gh_real_comp Z real co.2.1 co.2.1) a))
  intro pp xx pn xn
  apply gh_pc_congr Z (pc pn xn)
  intro t tf
  have rr {u} (h : Fn0_d w w u) := (real.2 u).mpr (fn0_function_l K h)
  have pr := rr (pn.2.2 t tf)
  have xr := rr (xn.2.2 t tf)
  obtain ⟨B,bx,pB⟩ := funL.2.2 _ pr
  obtain ⟨i,it,xi⟩ := fn.2.2 _ xr
  have mark : M.mem i B ↔ GhMarkedRow Z w R G U a (pp t) i := by
    refine (((chart _ _).mp pB).2 i).trans ⟨?_,fun h => ⟨it,i,(idlaw _ _).mpr ⟨it,rfl⟩,h⟩⟩
    rintro ⟨_,j,ij,h⟩
    exact ((idlaw _ _).mp ij).2 ▸ h
  have read y (yr : M.mem y R) := by
    have yf := fn0_of_function_l K ((real.2 _).mp yr)
    exact lift.2.2 y _ _ yr (rr (co.1.2.2 y yf)) (rr (co.2.1.2.2 y yf)) (spl y yf) i
  constructor
  · rintro ⟨y,yr,py,eq,bit⟩
    have yf := fn0_of_function_l K ((real.2 _).mp yr)
    have yi := (gh_test_equal_rank Z ord fn xr (rr (co.1.2.2 y yf)) xi).mp eq
    exact ⟨B,i,pB,xi,mark.mpr ⟨y,yr,py,(read y yr).mpr yi,l y,rr (co.1.2.2 y yf),bit ▸ spl y yf⟩⟩
  · rintro ⟨B',j,pB',xj,js⟩
    obtain rfl := funL.1.2 _ _ _ pB pB'
    obtain rfl := fn.1.2 _ _ _ xi xj
    obtain ⟨y,yr,py,yi,u,_,sp⟩ := mark.mp js
    have yf := fn0_of_function_l K ((real.2 _).mp yr)
    exact ⟨y,yr,py,(gh_test_equal_rank Z ord fn xr (rr (co.1.2.2 y yf)) xi).mpr
      ((read y yr).mp yi),(gh_split_eq Z real.1 (spl y yf) sp).2⟩

#print axioms vp_presented_universal_rows
end UltimateL.RouteCol
