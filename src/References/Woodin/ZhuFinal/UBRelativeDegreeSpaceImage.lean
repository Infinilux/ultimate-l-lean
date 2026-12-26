import UBRelativeSectionCapture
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
set_option maxHeartbeats 1500000

include Z W in
theorem relative_degree_space_image {R S D : N.Domain}
    (ords : ∀ a,M.IsOrdinal a→∃ i,e.map i=a)
    (space : RelDegreeSpace R S D) : RelDegreeSpace (e.map R) (e.map S) (e.map D) := by
  intro d
  constructor
  · intro dd
    obtain ⟨q,qd,rfl⟩ := (e.full D d).mp dd
    obtain ⟨x,xr,deg⟩ := (space q).mp qd
    exact ⟨e.map x,e.mem.mpr xr,(degree_reader_image Z W e ords).mp deg⟩
  · rintro ⟨x,xr,deg⟩
    obtain ⟨x0,x0r,rfl⟩ := (e.full R x).mp xr
    obtain ⟨q,qdeg⟩ := relative_degree W R S x0
    have qe := (degree_reader_image Z W e ords).mp qdeg
    have eq : e.map q=d := Z.1.eq_of_same_members _ _ fun y=>(qe y).trans (deg y).symm
    exact eq ▸ e.mem.mpr ((space q).mpr ⟨x0,x0r,qdeg⟩)

include Z W in
theorem relative_positive_image {R S G : N.Domain}
    (ords : ∀ a,M.IsOrdinal a→∃ i,e.map i=a)
    (pos : RelPositive R S G) : RelPositive (e.map R) (e.map S) (e.map G) := by
  intro c cr
  obtain ⟨c0,c0r,rfl⟩ := (e.full R c).mp cr
  obtain ⟨x,xr,xG,cx⟩ := pos c0 c0r
  exact ⟨e.map x,e.mem.mpr xr,e.mem.mpr xG,(vp_rel_image_iff Z W e ords).mp cx⟩

include Z W in
theorem relative_enum_witness_image {w R S P F x a : N.Domain}
    (ords : ∀ a,M.IsOrdinal a→∃ i,e.map i=a)
    (wit : RelEnumWitness W w R S P F x a) :
    RelEnumWitness Z (e.map w) (e.map R) (e.map S) (e.map P) (e.map F) (e.map x) (e.map a) := by
  obtain ⟨rel,d,b,dg,db,af,onto⟩ := wit
  refine ⟨(vp_rel_image_iff Z W e ords).mp rel,e.map d,e.map b,
    (degree_reader_image Z W e ords).mp dg,(entry_image Z W e _ _ _).mp db,
    image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full af,?_⟩
  intro y yb
  obtain ⟨v,vb,rfl⟩ := (e.full b y).mp yb
  obtain ⟨i,iw,iv⟩ := onto v vb
  exact ⟨e.map i,e.mem.mpr iw,(entry_image Z W e _ _ _).mp iv⟩

include Z W in
theorem relative_cone_image {R S c A D : N.Domain}
    (ords : ∀ a,M.IsOrdinal a→∃ i,e.map i=a)
    (space : RelDegreeSpace R S D) :
    RelCone R S c A ↔ RelCone (e.map R) (e.map S) (e.map c) (e.map A) := by
  have up := relative_degree_space_image Z W e ords space
  constructor
  · intro cone x xr d cx dg
    obtain ⟨x0,x0r,rfl⟩ := (e.full R x).mp xr
    obtain ⟨d0,d0d,rfl⟩ := (e.full D d).mp ((up d).mpr ⟨e.map x0,xr,dg⟩)
    exact e.mem.mpr (cone x0 x0r d0 ((vp_rel_image_iff Z W e ords).mpr cx)
      ((degree_reader_image Z W e ords).mpr dg))
  · intro cone x xr d cx dg
    exact e.mem.mp (cone (e.map x) (e.mem.mpr xr) (e.map d)
      ((vp_rel_image_iff Z W e ords).mp cx) ((degree_reader_image Z W e ords).mp dg))

include Z W in
theorem relative_martin_old_set {R S D U A : N.Domain} {U' : M.Domain}
    (ords : ∀ a,M.IsOrdinal a→∃ i,e.map i=a)
    (space : RelDegreeSpace R S D)
    (law : RelMartin R S D U)
    (law' : RelMartin (e.map R) (e.map S) (e.map D) U') :
    N.mem A U ↔ M.mem (e.map A) U' := by
  refine (law A).trans ((?_ : (N.MemberSubset A D ∧ ∃ c,N.mem c R ∧ RelCone R S c A) ↔
    (M.MemberSubset (e.map A) (e.map D) ∧ ∃ c,M.mem c (e.map R) ∧
      RelCone (e.map R) (e.map S) c (e.map A))).trans (law' _).symm)
  refine and_congr (image_subset_iff_l e.map e.inj e.full).symm ⟨?_,?_⟩
  · rintro ⟨c,cr,cone⟩
    exact ⟨e.map c,e.mem.mpr cr,(relative_cone_image Z W e ords space).mp cone⟩
  · rintro ⟨c,cr,cone⟩
    obtain ⟨c0,c0r,rfl⟩ := (e.full R c).mp cr
    exact ⟨c0,c0r,(relative_cone_image Z W e ords space).mpr cone⟩

#print axioms relative_degree_space_image
#print axioms relative_enum_witness_image
#print axioms relative_martin_old_set
end UltimateL.HODSeat.RelativeDegree
