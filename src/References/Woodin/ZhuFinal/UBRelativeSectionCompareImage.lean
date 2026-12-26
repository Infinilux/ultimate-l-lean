import UBRelativeDegreeSpaceImage
namespace UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong UltimateL.RouteOrdGame
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "K" => ZF.modelsKP Z
local_alias "K0" => ZF.modelsKP W
set_option maxHeartbeats 1700000

include Z W in
theorem relative_section_image {D F V g : N.Domain} (sec : RelSection D F V g) :
    RelSection (e.map D) (e.map F) (e.map V) (e.map g) := by
  have gf := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full
    (fn0_function_l K0 sec.1)
  refine ⟨fn0_of_function_l K gf,?_⟩
  intro d a v da dv
  obtain ⟨d0,v0,r,rfl,rfl⟩ := image_entry_pull_l K0 Z.1 e.map e.inj e.full dv
  obtain ⟨i,a0,id,eq,rfl⟩ := image_entry_pull_l K0 Z.1 e.map e.inj e.full da
  have ei : i=d0 := e.inj eq
  subst i
  exact e.mem.mpr (sec.2 d0 a0 v0 id r)

include Z W in
/-- Generic cone agreement for a predicate on degrees that is
absolute on all old degrees. Capturing the section values does
not require capturing the outer measure as a set. -/
theorem old_degree_large_iff {R S D U : N.Domain} {U' : M.Domain}
    (ords : ∀ a,M.IsOrdinal a→∃ i,e.map i=a)
    (space : RelDegreeSpace R S D) (law : RelMartin R S D U)
    (law' : RelMartin (e.map R) (e.map S) (e.map D) U')
    {A : N.Domain} (pred : M.Domain→Prop) (pred0 : N.Domain→Prop)
    (old : ∀ d,N.mem d A↔N.mem d D∧pred0 d)
    (agree : ∀ d,N.mem d D→(pred0 d↔pred (e.map d))) :
    (∃ B,N.mem B U∧∀ d,N.mem d B→pred0 d) ↔
      (∃ B,M.mem B U'∧∀ d,M.mem d B→pred d) := by
  have oldImage : ∀ d,M.mem d (e.map A)↔M.mem d (e.map D)∧pred d := by
    intro d
    constructor
    · intro da
      obtain ⟨d0,d0a,rfl⟩ := (e.full A d).mp da
      obtain ⟨dd,p⟩ := (old d0).mp d0a
      exact ⟨e.mem.mpr dd,(agree d0 dd).mp p⟩
    · rintro ⟨dd,p⟩
      obtain ⟨d0,d0d,rfl⟩ := (e.full D d).mp dd
      exact e.mem.mpr ((old d0).mpr ⟨d0d,(agree d0 d0d).mpr p⟩)
  have eq : N.mem A U ↔ M.mem (e.map A) U' :=
    relative_martin_old_set Z W e ords space law law'
  constructor
  · rintro ⟨B,bu,p⟩
    obtain ⟨_,c,cr,cone⟩ := (law B).mp bu
    have au : N.mem A U := by
      refine (law A).mpr ⟨fun d da=>((old d).mp da).1,c,cr,?_⟩
      intro x xr d cx dg
      exact (old d).mpr ⟨(space d).mpr ⟨x,xr,dg⟩,p d (cone x xr d cx dg)⟩
    exact ⟨e.map A,eq.mp au,fun d da=>((oldImage d).mp da).2⟩
  · rintro ⟨B,bu,p⟩
    obtain ⟨_,c,cr,cone⟩ := (law' B).mp bu
    have space' := relative_degree_space_image Z W e ords space
    have au : M.mem (e.map A) U' := by
      refine (law' _).mpr ⟨fun d da=>((oldImage d).mp da).1,c,cr,?_⟩
      intro x xr d cx dg
      exact (oldImage d).mpr ⟨(space' d).mpr ⟨x,xr,dg⟩,p d (cone x xr d cx dg)⟩
    exact ⟨A,eq.mpr au,fun d da=>((old d).mp da).2⟩

include Z W in
theorem relative_section_eq_image {R S D U g h : N.Domain} {U' : M.Domain}
    (ords : ∀ a,M.IsOrdinal a→∃ i,e.map i=a)
    (space : RelDegreeSpace R S D) (law : RelMartin R S D U)
    (law' : RelMartin (e.map R) (e.map S) (e.map D) U') :
    RelEq U g h ↔ RelEq U' (e.map g) (e.map h) := by
  obtainₛ A,ar := ⟪d∈D | ∃ v,rd_entry0_sat_l(d,v,g) ∧ rd_entry0_sat_l(d,v,h)⟫
  apply old_degree_large_iff Z W e ords space law law' (A:=A)
    (fun d=>∃ v,Rd_entry_d d v (e.map g)∧Rd_entry_d d v (e.map h))
    (fun d=>∃ v,Rd_entry_d d v g∧Rd_entry_d d v h) ar
  intro d dd
  constructor
  · rintro ⟨v,dv,dh⟩
    exact ⟨e.map v,(entry_image Z W e _ _ _).mp dv,(entry_image Z W e _ _ _).mp dh⟩
  · rintro ⟨v,dv,dh⟩
    obtain ⟨d0,v0,r,eq,rfl⟩ := image_entry_pull_l K0 Z.1 e.map e.inj e.full dv
    have ed : d0=d := e.inj eq
    subst d0
    exact ⟨v0,r,(entry_image Z W e _ _ _).mpr dh⟩

include Z W in
theorem relative_section_lt_image {R S D U g h : N.Domain} {U' : M.Domain}
    (ords : ∀ a,M.IsOrdinal a→∃ i,e.map i=a)
    (space : RelDegreeSpace R S D) (law : RelMartin R S D U)
    (law' : RelMartin (e.map R) (e.map S) (e.map D) U') :
    RelLt U g h ↔ RelLt U' (e.map g) (e.map h) := by
  obtainₛ A,ar := ⟪d∈D | ∃ v t,rd_entry0_sat_l(d,v,g) ∧ rd_entry0_sat_l(d,t,h) ∧ v ∈ t⟫
  apply old_degree_large_iff Z W e ords space law law' (A:=A)
    (fun d=>∃ v t,Rd_entry_d d v (e.map g)∧Rd_entry_d d t (e.map h)∧M.mem v t)
    (fun d=>∃ v t,Rd_entry_d d v g∧Rd_entry_d d t h∧N.mem v t) ar
  intro d dd
  constructor
  · rintro ⟨v,t,dv,dt,vt⟩
    exact ⟨e.map v,e.map t,(entry_image Z W e _ _ _).mp dv,
      (entry_image Z W e _ _ _).mp dt,e.mem.mpr vt⟩
  · rintro ⟨v,t,dv,dt,vt⟩
    obtain ⟨d0,v0,r,eq,rfl⟩ := image_entry_pull_l K0 Z.1 e.map e.inj e.full dv
    have ed : d0=d := e.inj eq
    subst d0
    obtain ⟨d1,t0,s,eq,rfl⟩ := image_entry_pull_l K0 Z.1 e.map e.inj e.full dt
    have ed : d1=d := e.inj eq
    subst d1
    exact ⟨v0,t0,r,s,e.mem.mp vt⟩

#print axioms relative_section_image
#print axioms relative_section_eq_image
#print axioms relative_section_lt_image
end UltimateL.HODSeat.RelativeDegree
