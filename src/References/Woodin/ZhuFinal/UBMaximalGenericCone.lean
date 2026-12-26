import UBMaximalInvariantRank
import ColumnBoundFactorQuotient
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 1800000

theorem vp_generic_hits_cone {w R S P L c : M.Domain} {G : M.Domain → Prop}
    (real : Baire_d J w R) (cr : M.mem c R)
    (pc : ∀ p,M.mem p P ↔ M.MemberSubset p R ∧ RelPositive R S p)
    (order : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset p q)
    (gen : Generic_d M P L P G) :
    ∃ p,G p ∧ ∀ x,M.mem x p → RelLe S c x := by
  obtainₛ D,dr := ⟪p ∈ P | ∀ x ∈ p,RelLe(S,c,x)⟫
  obtain ⟨b,bg⟩ := gen.inhabited
  have dense : Dense_d M P L P (fun p=>M.mem p D) b := by
    intro q qb
    obtainₛ A,ar := ⟪x ∈ q | RelLe(S,c,x)⟫
    have qp := (pc q).mp qb.1
    have aq : M.MemberSubset A q := fun x ax=>((ar x).mp ax).1
    have ap : RelPositive R S A := by
      intro r rr
      obtain ⟨u,ur,cu,ru⟩ := rel_le_canonical_pair Z (S:=S) real cr rr
      obtain ⟨x,xr,xq,ux⟩ := qp.2 u ur
      exact ⟨x,xr,(ar x).mpr ⟨xq,rel_le_trans Z cu ux⟩,rel_le_trans Z ru ux⟩
    have aP := (pc A).mpr ⟨fun x ax=>qp.1 x (aq x ax),ap⟩
    exact ⟨A,⟨aP,fun e=>KP.mem_irrefl_d K P (e ▸ aP),(order A q).mpr ⟨aP,qb.1,aq⟩⟩,
      (dr A).mpr ⟨aP,fun x ax=>((ar x).mp ax).2⟩⟩
  obtain ⟨p,pg,pd⟩ := gen.meets b bg D dense
  exact ⟨p,pg,((dr p).mp pd).2⟩

theorem vp_generic_invariant_set {w R S P L A : M.Domain} {G : M.Domain → Prop}
    (real : Baire_d J w R) (ad : AD_d J)
    (pc : ∀ p,M.mem p P ↔ M.MemberSubset p R ∧ RelPositive R S p)
    (order : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset p q)
    (gen : Generic_d M P L P G)
    (sub : M.MemberSubset A R)
    (inv : ∀ x y,M.mem x R → M.mem y R → RelLe S x y → RelLe S y x →
      (M.mem x A ↔ M.mem y A)) :
    (∃ c,M.mem c R ∧ ∀ x,M.mem x R → RelLe S c x → M.mem x A) ↔
    (∃ p,G p ∧ M.MemberSubset p A) := by
  constructor
  · rintro ⟨c,cr,cone⟩
    obtain ⟨p,pg,h⟩ := vp_generic_hits_cone Z real cr pc order gen
    exact ⟨p,pg,fun x xp=>cone x (((pc p).mp (gen.proper p pg).1).1 x xp) (h x xp)⟩
  · rintro ⟨p,pg,pa⟩
    obtain ⟨c,cr,h⟩ := relative_cone_dichotomy Z real ad sub inv
    rcases h with yes|no
    · exact ⟨c,cr,yes⟩
    · obtain ⟨x,xr,xp,cx⟩ := ((pc p).mp (gen.proper p pg).1).2 c cr
      exact (no x xr cx (pa x xp)).elim

theorem vp_generic_invariant_compare {w R S P L f g γ : M.Domain} {G : M.Domain → Prop}
    (real : Baire_d J w R) (ad : AD_d J)
    (pc : ∀ p,M.mem p P ↔ M.MemberSubset p R ∧ RelPositive R S p)
    (order : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset p q)
    (gen : Generic_d M P L P G)
    (ff : M.IsSetFunctionFromTo J f R γ) (gf : M.IsSetFunctionFromTo J g R γ)
    (fi : VpInvariant (M:=M) S f) (gi : VpInvariant (M:=M) S g) :
    (VpInvEq (M:=M) R S f g ↔ ∃ p,G p ∧ GroundEqOn f g p) ∧
    (VpInvLt (M:=M) R S f g ↔ ∃ p,G p ∧ GroundMemOn f g p) := by
  have shift {h x y a : M.Domain} (hf : M.IsSetFunctionFromTo J h R γ)
      (hi : VpInvariant (M:=M) S h) (yr : M.mem y R)
      (xy : RelLe S x y) (yx : RelLe S y x) (xa : Rd_entry_d x a h) : Rd_entry_d y a h := by
    obtain ⟨b,_,yb⟩ := hf.2.2 y yr
    exact (Z.1.eq_of_same_members _ _ (hi x y a b xa yb ⟨xy,yx⟩)).symm ▸ yb
  obtainₛ A,ar := ⟪x ∈ R | ∃ a,rd_entry0_sat_l(x,a,f) ∧ rd_entry0_sat_l(x,a,g)⟫
  obtainₛ B,br := ⟪x ∈ R | ∃ a b,rd_entry0_sat_l(x,a,f) ∧ rd_entry0_sat_l(x,b,g) ∧ a ∈ b⟫
  have ia x y (xr : M.mem x R) (yr : M.mem y R) (xy : RelLe S x y) (yx : RelLe S y x) :
      M.mem x A ↔ M.mem y A := by
    have one {x y : M.Domain} (yr : M.mem y R) (xy : RelLe S x y) (yx : RelLe S y x) (xa : M.mem x A) :
        M.mem y A := by
      obtain ⟨_,a,xf,xg⟩ := (ar x).mp xa
      exact (ar y).mpr ⟨yr,a,shift ff fi yr xy yx xf,shift gf gi yr xy yx xg⟩
    exact ⟨one yr xy yx,one xr yx xy⟩
  have ib x y (xr : M.mem x R) (yr : M.mem y R) (xy : RelLe S x y) (yx : RelLe S y x) :
      M.mem x B ↔ M.mem y B := by
    have one {x y : M.Domain} (yr : M.mem y R) (xy : RelLe S x y) (yx : RelLe S y x) (xb : M.mem x B) :
        M.mem y B := by
      obtain ⟨_,a,b,xf,xg,ab⟩ := (br x).mp xb
      exact (br y).mpr ⟨yr,a,b,shift ff fi yr xy yx xf,shift gf gi yr xy yx xg,ab⟩
    exact ⟨one yr xy yx,one xr yx xy⟩
  have a := vp_generic_invariant_set Z real ad pc order gen (fun x xa=>((ar x).mp xa).1) ia
  have b := vp_generic_invariant_set Z real ad pc order gen (fun x xb=>((br x).mp xb).1) ib
  constructor
  · refine Iff.trans ?_ (a.trans ?_)
    · constructor
      · rintro ⟨c,cr,law⟩
        refine ⟨c,cr,fun x xr cx=>?_⟩
        obtain ⟨i,j,xi,xj,ij⟩ := law x xr cx
        obtain rfl := Z.1.eq_of_same_members i j ij
        exact (ar x).mpr ⟨xr,i,xi,xj⟩
      · rintro ⟨c,cr,law⟩
        refine ⟨c,cr,fun x xr cx=>?_⟩
        obtain ⟨_,i,xi,xj⟩ := (ar x).mp (law x xr cx)
        exact ⟨i,i,xi,xj,fun _=>Iff.rfl⟩
    · refine exists_congr fun p=>and_congr_right fun pg=>?_
      exact ⟨fun h x xp=>((ar x).mp (h x xp)).2,fun h x xp=>(ar x).mpr
        ⟨((pc p).mp (gen.proper p pg).1).1 x xp,h x xp⟩⟩
  · refine Iff.trans ?_ (b.trans ?_)
    · constructor
      · rintro ⟨c,cr,law⟩
        exact ⟨c,cr,fun x xr cx=>(br x).mpr ⟨xr,law x xr cx⟩⟩
      · rintro ⟨c,cr,law⟩
        exact ⟨c,cr,fun x xr cx=>((br x).mp (law x xr cx)).2⟩
    · refine exists_congr fun p=>and_congr_right fun pg=>?_
      exact ⟨fun h x xp=>((br x).mp (h x xp)).2,fun h x xp=>(br x).mpr
        ⟨((pc p).mp (gen.proper p pg).1).1 x xp,h x xp⟩⟩

/-- Every old ordinal-valued function has an old invariant representative
with true equality on a member of the actual positive generic. -/
theorem vp_generic_invariant_rep {w R S P L F I γ f : M.Domain} {G : M.Domain → Prop}
    (pc : ∀ p,M.mem p P ↔ M.MemberSubset p R ∧ RelPositive R S p)
    (order : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset p q)
    (gen : Generic_d M P L P G)
    (space : M.IsFunctionSpace J F R γ)
    (inv : ∀ h,M.mem h I ↔ M.mem h F ∧ VpInvariant (M:=M) S h)
    (ord : M.IsOrdinal γ) (ne : ∃ o,M.mem o γ) (ff : M.mem f F) :
    ∃ h,M.mem h I ∧ ∃ p,G p ∧ GroundEqOn f h p := by
  -- Keep the existing public parameter for compatibility.
  have _ := w
  obtainₛ D,dr := ⟪p ∈ P | ∃ h ∈ I,∀ x ∈ p,∃ a,rd_entry0_sat_l(x,a,f) ∧ rd_entry0_sat_l(x,a,h)⟫
  obtain ⟨b,bg⟩ := gen.inhabited
  obtain ⟨o,og⟩ := ne
  have dense : Dense_d M P L P (fun p=>M.mem p D) b := by
    intro q qb
    obtain ⟨qs,qp⟩ := (pc q).mp qb.1
    obtain ⟨p,h,pq,pp,hf,hi,eq⟩ := vp_positive_ordinal_min Z qs qp ord og ((space f).mp ff)
    have pP := (pc p).mpr ⟨fun x xp=>qs x (pq x xp),pp⟩
    have hI := (inv h).mpr ⟨(space h).mpr hf,fun x y a b xa yb xy=>
      hi x y a b xa yb xy ▸ fun _=>Iff.rfl⟩
    exact ⟨p,⟨pP,fun e=>KP.mem_irrefl_d K P (e ▸ pP),(order p q).mpr ⟨pP,qb.1,pq⟩⟩,
      (dr p).mpr ⟨pP,h,hI,eq⟩⟩
  obtain ⟨p,pg,pd⟩ := gen.meets b bg D dense
  obtain ⟨_,h,hi,eq⟩ := (dr p).mp pd
  exact ⟨h,hi,p,pg,eq⟩

#print axioms vp_generic_invariant_compare
#print axioms vp_generic_invariant_rep
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
