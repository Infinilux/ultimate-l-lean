import ColumnLocalComparison
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate BinaryPositive / binaryPositive_m (b i) in M using K :=
  ⟪∃ y,KP.succ0_sat_l(y,i) ∧ rd_entry0_sat_l(i,y,b)⟫
set_predicate BinarySubset / binarySubset_m (w b A) in M using K :=
  ⟪∀ i,i ∈ A ↔ i ∈ w ∧ BinaryPositive(b,i)⟫

include Z in
theorem binary_subset_exists {w b : M.Domain} :
    ∃ A,BinarySubset (M:=M) w b A := by
  obtainₛ A,ar := ⟪i ∈ w | BinaryPositive(b,i)⟫
  exact ⟨A,ar⟩

include Z in
theorem binary_from_subset {w A : M.Domain} (hw : M.IsOmega w)
    (sub : M.MemberSubset A w) :
    ∃ b,Bc_binary_d w b ∧ BinarySubset (M:=M) w b A := by
  obtain ⟨o,oe,ow⟩ := hw.1.1
  obtainₛ (point) b,bf,br := ⟪i ∈ w ↦ y ∈ w | y ∈ w ∧
    ((i ∈ A ∧ KP.succ0_sat_l(y,i)) ∨ (i ∉ A ∧ y=o))⟫ using J
  case total =>
    intro i iw
    by_cases ia : M.mem i A
    · obtain ⟨y,ys,yw⟩ := hw.1.2 i iw
      exact ⟨y,yw,.inl ⟨ia,ys⟩⟩
    · exact ⟨o,ow,.inr ⟨ia,rfl⟩⟩
  case unique =>
    rintro i iw y z ⟨yw,hy⟩ ⟨zw,hz⟩
    rcases hy with ⟨ia,ys⟩|⟨nia,rfl⟩
    · rcases hz with ⟨_,zs⟩|⟨nia,_⟩
      · exact ys.eq Z.1 zs
      · exact (nia ia).elim
    · rcases hz with ⟨ia,_⟩|⟨_,rfl⟩
      · exact (nia ia).elim
      · rfl
  refine ⟨b,⟨fn0_of_function_l K bf,?_⟩,?_⟩
  · intro i y iy
    exact ((br i y).mp iy).2.2.elim (fun h=>.inr h.2) (fun h=>.inl (h.2.symm ▸ oe))
  · intro i
    constructor
    · intro ia
      have iw := sub i ia
      obtain ⟨y,ys,yw⟩ := hw.1.2 i iw
      exact ⟨iw,y,ys,(br i y).mpr ⟨iw,yw,.inl ⟨ia,ys⟩⟩⟩
    · rintro ⟨iw,y,ys,iy⟩
      exact ((br i y).mp iy).2.2.elim And.left (fun h=>(oe i (h.2 ▸ ys.predecessor_mem)).elim)

variable {Q : Structure.{0}} (V : Q.Models ZF) (e : FullMap Q M)
include Z V in
theorem binary_subset_image {w b A : Q.Domain} :
    BinarySubset (M:=Q) w b A ↔ BinarySubset (M:=M) (e.map w) (e.map b) (e.map A) := by
  have pos i : BinaryPositive (M:=Q) b i ↔ BinaryPositive (M:=M) (e.map b) (e.map i) := by
    constructor
    · rintro ⟨y,ys,iy⟩
      exact ⟨e.map y,(image_successor_iff_l (ZF.modelsKP V) Z.1 e.map e.inj e.full).mp ys,
        (image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP V)) Z.1 ..).mp iy⟩
    · rintro ⟨y,ys,iy⟩
      obtain ⟨i',y',iy',ii,rfl⟩ := image_entry_pull_l (ZF.modelsKP V) Z.1 e.map e.inj e.full iy
      have eq := e.inj ii
      subst i'
      exact ⟨y',(image_successor_iff_l (ZF.modelsKP V) Z.1 e.map e.inj e.full).mpr ys,iy'⟩
  constructor
  · intro ar i
    constructor
    · intro ia
      obtain ⟨n,na,rfl⟩ := (e.full A i).mp ia
      exact ⟨e.mem.mpr ((ar n).mp na).1,(pos n).mp ((ar n).mp na).2⟩
    · rintro ⟨iw,ip⟩
      obtain ⟨n,nw,rfl⟩ := (e.full w i).mp iw
      exact e.mem.mpr ((ar n).mpr ⟨nw,(pos n).mpr ip⟩)
  · intro ar i
    exact ⟨fun ia=>⟨e.mem.mp ((ar (e.map i)).mp (e.mem.mpr ia)).1,(pos i).mpr ((ar (e.map i)).mp (e.mem.mpr ia)).2⟩,
      fun ⟨iw,ip⟩=>e.mem.mp ((ar (e.map i)).mpr ⟨e.mem.mpr iw,(pos i).mp ip⟩)⟩

#print axioms binary_from_subset
#print axioms binary_subset_image
end UltimateL.RouteCol
