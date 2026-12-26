import ColumnGroundEqTable
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

def MatchGraph (S R E a b : M.Domain) : Prop :=
  (∀ u,M.mem u S → Rd_entry_d u a R → ∃ v,M.mem v S ∧ Rd_entry_d v b R ∧ Rd_entry_d u v E) ∧
  (∀ v,M.mem v S → Rd_entry_d v b R → ∃ u,M.mem u S ∧ Rd_entry_d u a R ∧ Rd_entry_d u v E)

def ExactBisimGraph (S R E : M.Domain) : Prop :=
  ∀ a b,M.mem a S → M.mem b S → (Rd_entry_d a b E ↔ MatchGraph S R E a b)

include Z in
theorem matching_bisim_unique {S R E G : M.Domain}
    (edge : ∀ a b, Rd_entry_d a b R → ∃ p, Entry_d M a p b)
    (ea : ExactBisimGraph S R E) (ga : ExactBisimGraph S R G) :
    ∀ a b,M.mem a S → M.mem b S → (Rd_entry_d a b E ↔ Rd_entry_d a b G) := by
  obtainₛ D,dr := ⟪a ∈ S | ∃ b ∈ S,
    (rd_entry0_sat_l(a,b,E) ∧ ¬ rd_entry0_sat_l(a,b,G)) ∨
    (rd_entry0_sat_l(a,b,G) ∧ ¬ rd_entry0_sat_l(a,b,E))⟫ using J
  have no : ∀ a,¬ M.mem a D := by
    intro a ad
    obtain ⟨s,sd,min⟩ := entry_min_l Z ⟨a,ad⟩
    obtain ⟨ss,t,ts,bad⟩ := (dr s).mp sd
    have ih u v (us : M.mem u S) (vs : M.mem v S) (ur : Rd_entry_d u s R) :
        Rd_entry_d u v E ↔ Rd_entry_d u v G := by
      obtain ⟨p,up⟩ := edge u s ur
      have nd := min u p up
      exact ⟨fun uv=>Classical.byContradiction fun ng=>nd ((dr u).mpr ⟨us,v,vs,.inl ⟨uv,ng⟩⟩),
        fun uv=>Classical.byContradiction fun ne=>nd ((dr u).mpr ⟨us,v,vs,.inr ⟨uv,ne⟩⟩)⟩
    have same : MatchGraph S R E s t ↔ MatchGraph S R G s t := by
      refine ⟨fun h=>⟨?_,?_⟩,fun h=>⟨?_,?_⟩⟩
      · intro u us ur
        obtain ⟨v,vs,vr,uv⟩ := h.1 u us ur
        exact ⟨v,vs,vr,(ih u v us vs ur).mp uv⟩
      · intro v vs vr
        obtain ⟨u,us,ur,uv⟩ := h.2 v vs vr
        exact ⟨u,us,ur,(ih u v us vs ur).mp uv⟩
      · intro u us ur
        obtain ⟨v,vs,vr,uv⟩ := h.1 u us ur
        exact ⟨v,vs,vr,(ih u v us vs ur).mpr uv⟩
      · intro v vs vr
        obtain ⟨u,us,ur,uv⟩ := h.2 v vs vr
        exact ⟨u,us,ur,(ih u v us vs ur).mpr uv⟩
    have eq := (ea s t ss ts).trans (same.trans (ga s t ss ts).symm)
    exact bad.elim (fun ⟨h,k⟩=>k (eq.mp h)) fun ⟨h,k⟩=>k (eq.mpr h)
  intro a b as bs
  exact ⟨fun h=>Classical.byContradiction fun k=>no a ((dr a).mpr ⟨as,b,bs,.inl ⟨h,k⟩⟩),
    fun h=>Classical.byContradiction fun k=>no a ((dr a).mpr ⟨as,b,bs,.inr ⟨h,k⟩⟩)⟩

include Z in
theorem value_eq_bisim {S R V F : M.Domain} (val : Wc_map_d (M:=M) S R V F) :
    ∃ E, ExactBisimGraph S R E ∧ ∀ a b x y,Rd_entry_d a x F → Rd_entry_d b y F →
      (Rd_entry_d a b E ↔ x=y) := by
  obtainₛ E,_ep,er := ⟪a,b ∈ S | ∃ x,rd_entry0_sat_l(a,x,F) ∧ rd_entry0_sat_l(b,x,F)⟫ using J
  let fn := fn0_function_l K val.function
  have eq a b x y (ax : Rd_entry_d a x F) (by' : Rd_entry_d b y F) :
      Rd_entry_d a b E ↔ x=y := by
    constructor
    · intro ab
      obtain ⟨_,_,w,aw,bw⟩ := (er a b).mp ab
      exact (fn.1.2 a x w ax aw).trans (fn.1.2 b y w by' bw).symm
    · intro same
      exact (er a b).mpr ⟨(val.function.bound_l ax).1,(val.function.bound_l by').1,x,ax,same.symm ▸ by'⟩
  refine ⟨E,?_,eq⟩
  intro a b as bs
  obtain ⟨x,xv,ax⟩ := fn.2.2 a as
  obtain ⟨y,yv,by'⟩ := fn.2.2 b bs
  constructor
  · intro ab
    have same := (eq a b x y ax by').mp ab
    refine ⟨?_,?_⟩
    · intro u us ur
      obtain ⟨z,zv,uz⟩ := fn.2.2 u us
      have zx := (val.equation a as x xv ax z zv).mpr ⟨u,us,ur,uz⟩
      obtain ⟨v,vs,vr,vz⟩ := (val.equation b bs y yv by' z zv).mp (same ▸ zx)
      exact ⟨v,vs,vr,(eq u v z z uz vz).mpr rfl⟩
    · intro v vs vr
      obtain ⟨z,zv,vz⟩ := fn.2.2 v vs
      have zy := (val.equation b bs y yv by' z zv).mpr ⟨v,vs,vr,vz⟩
      obtain ⟨u,us,ur,uz⟩ := (val.equation a as x xv ax z zv).mp (same.symm ▸ zy)
      exact ⟨u,us,ur,(eq u v z z uz vz).mpr rfl⟩
  · intro mt
    apply (eq a b x y ax by').mpr
    apply Z.1.eq_of_same_members x y
    intro z
    constructor
    · intro zx
      have zv := val.transitive x xv z zx
      obtain ⟨u,us,ur,uz⟩ := (val.equation a as x xv ax z zv).mp zx
      obtain ⟨v,vs,vr,uv⟩ := mt.1 u us ur
      obtain ⟨q,qv,vq⟩ := fn.2.2 v vs
      have same := (eq u v z q uz vq).mp uv
      exact (val.equation b bs y yv by' z zv).mpr ⟨v,vs,vr,same.symm ▸ vq⟩
    · intro zy
      have zv := val.transitive y yv z zy
      obtain ⟨v,vs,vr,vz⟩ := (val.equation b bs y yv by' z zv).mp zy
      obtain ⟨u,us,ur,uv⟩ := mt.2 v vs vr
      obtain ⟨q,qv,uq⟩ := fn.2.2 u us
      have same := (eq u v q z uq vz).mp uv
      exact (val.equation a as x xv ax z zv).mpr ⟨u,us,ur,same ▸ uq⟩
#print axioms matching_bisim_unique
#print axioms value_eq_bisim
end UltimateL.RouteCol
