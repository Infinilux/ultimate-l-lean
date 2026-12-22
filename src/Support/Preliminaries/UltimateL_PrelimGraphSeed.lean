import UltimateL_SeedChart
namespace UltimateL.Seed
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.CollapseTrace
universe u v w z
variable {M : Structure.{u}} {N : Structure.{v}} {E : Structure.{w}} {W : Structure.{z}}

/-- Read a seed from the actual image of the representative:
the source of the image operation is ⋃ dom(f). -/
set_predicate GraphSeed_d / graphSeed_m (σ f y) in W using (Extensional W) :=
  ⟪∃ F t, Rd_entry_d(f,F,σ) ∧ Rd_entry_d(t,y,F) ∧
    ∀ z, z ∈ t ↔ (∃ x b v, Rd_entry_d(x,b,f) ∧ v ∈ x ∧ Rd_entry_d(v,z,σ))⟫

variable {j : M.Domain → N.Domain} {P : M.Domain} (el : Pe_d (M := M) (N := N) j)
  (m : M.Models KP) (n : N.Models KP)
  (w : W.Models ZF)
  {l : M.Domain → W.Domain} (il : Function.Injective l)
  (fl : ∀ x y, W.mem y (l x) ↔ ∃ t, M.mem t x ∧ l t = y)
  {ι : N.Domain → W.Domain} (ii : Function.Injective ι)
  (fi : ∀ x y, W.mem y (ι x) ↔ ∃ t, N.mem t x ∧ ι t = y)
  {σ : W.Domain} (graph : ∀ x y, Rd_entry_d (l x) y σ ↔ y = ι (j x))

include w il fl ii fi graph in
theorem graph_seed (r : Ft_rep_m (kp_pair_l m) (Induced M N j P)) (y : W.Domain) :
    GraphSeed_d σ (l r.graph) y ↔ y = ι (value el m n r) := by
  obtain ⟨t,st,ev⟩ := value_spec el m n r
  have trace (z) : W.mem z (ι t) ↔
      ∃ x b v, Rd_entry_d x b (l r.graph) ∧ W.mem v x ∧ Rd_entry_d v z σ := by
    rw [fi]
    constructor
    · rintro ⟨u,ht,rfl⟩
      obtain ⟨v,hv,rfl⟩ := (st u).mp ht
      obtain ⟨x,hx,vx⟩ := (r.union v).mp hv
      obtain ⟨b,xb⟩ := (r.domain x).mp hx
      exact ⟨l x,l b,l v,(image_entry_iff_l l il fl (KP.exists_pair m) w.1 _ _ _).mp xb,
        (fl x _).mpr ⟨_,vx,rfl⟩,(graph v _).mpr rfl⟩
    · rintro ⟨x,b,v,xb,vx,vz⟩
      obtain ⟨a,c,ac,rfl,rfl⟩ := image_entry_pull_l m w.1 l il fl xb
      obtain ⟨u,ua,rfl⟩ := (fl a _).mp vx
      exact ⟨j u,(st _).mpr ⟨u,(r.union _).mpr ⟨a,(r.domain a).mpr ⟨c,ac⟩,ua⟩,rfl⟩,
        ((graph u _).mp vz).symm⟩
  constructor
  · rintro ⟨F,t',g,e,read⟩
    obtain rfl := (graph _ _).mp g
    have ht : t' = ι t := w.1.eq_of_same_members _ _ (fun z => (read z).trans (trace z).symm)
    subst t'
    obtain ⟨x,b,xb,xe,rfl⟩ := image_entry_pull_l n w.1 ι ii fi e
    obtain rfl := ii xe
    exact congrArg ι ((graph_map el m n r).2 _ _ _ xb ev)
  · rintro rfl
    exact ⟨_,ι t,(graph _ _).mpr rfl,
      (image_entry_iff_l ι ii fi (KP.exists_pair n) w.1 _ _ _).mp ev,trace⟩

set_predicate SeedMismatch_d / seedMismatch_m (σ A q k x) in W using (Extensional W) :=
  ⟪∃ v ∈ A, ∃ b y, Rd_entry_d(v,b,q) ∧ Rd_entry_d(b,x,k) ∧
    graphSeed_sat_l(σ,v,y) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(x,y)⟫

include w in
theorem seed_mismatch (σ A q k U : W.Domain) :
    ∃ Bad, ∀ x, W.mem x Bad ↔ W.mem x U ∧ ∃ v, W.mem v A ∧ ∃ b y,
      Rd_entry_d v b q ∧ Rd_entry_d b x k ∧ GraphSeed_d σ v y ∧ x ≠ y := by
  obtainₛ Bad,test := ⟪x ∈ U | seedMismatch_sat_l(σ,A,q,k,x)⟫
  exact ⟨Bad,test⟩

variable {R X T : M.Domain} {G : M.Domain → Prop} (Z : M.Models ZF)
  (order : OrderGraph M P R) (gen : Generic_d M P R P G)
  {e : M.Domain → E.Domain} {H A q C U k a : E.Domain}
  (ze : E.Models ZF) (inj : Function.Injective e)
  (full : ∀ x y, E.mem y (e x) ↔ ∃ z, M.mem z x ∧ e z = y)
  (hH : ∀ y, E.mem y H ↔ ∃ b, G b ∧ e b = y)
  {d : E.Domain → W.Domain} (di : Function.Injective d)
  (fd : ∀ x y, W.mem y (d x) ↔ ∃ t, E.mem t x ∧ d t = y)

local notation "I" => kp_pair_l (ZF.modelsKP Z)
local notation "F" => ft_structure_l Z order gen
include ze inj full hH gen w fi di fd

/-- Equality between any bounded chart and the actual seed, assuming only
the local isomorphism and a set graph describing the seed evaluation.
Minimality takes place in W, not over an externally well-founded relation. -/
theorem internal_chart_agrees
    (selects : ∀ s r : Ft_rep_m I G, Fe_bounded_d Z X s → Fe_bounded_d Z X r →
      (Fe_selected_d H (e T) (e s.graph) (e r.graph) ↔ Ft_mem_d I s r))
    {f : M.Domain} (chart : Chart (e X) H (e T) (e f) A C q U k a)
    {p : (F).Domain} (img : Ft_image_d Z order gen X p)
    (closed : ∀ r : Ft_rep_m I G, M.IsSetFunctionFromTo I r.graph r.condition X →
      M.mem r.graph X)
    {Y : N.Domain} {π : (F).Domain → N.Domain} (iso : IsoBelow F N p Y π)
    (tr : N.TransitiveSet Y)
    (read : ∀ r : Ft_rep_m I G, ∀ y, GraphSeed_d σ (d (e r.graph)) y ↔
      y = ι (π (ft_class_l Z order gen r))) :
    ∃ r : Ft_rep_m I G, r.graph = f ∧ d a = ι (π (ft_class_l Z order gen r)) := by
  have source (r : Ft_rep_m I G) (br : Fe_bounded_d Z X r) :
      (F).mem (ft_class_l Z order gen r) p :=
    (mem_image_iff Z order gen img).mpr ⟨r,rfl,fn0_function_l (ZF.modelsKP Z) br.2⟩
  have atom (s r : Ft_rep_m I G) (bs : Fe_bounded_d Z X s) (br : Fe_bounded_d Z X r) :
      Fe_selected_d H (e T) (e s.graph) (e r.graph) ↔
        (F).mem (ft_class_l Z order gen s) (ft_class_l Z order gen r) :=
    (selects s r bs br).trans (ft_class_member_l Z order gen s r).symm
  obtain ⟨Bad,bad⟩ := seed_mismatch w σ (d A) (d q) (d k) (d U)
  have detect (r : Ft_rep_m I G) {B x} (rb : Rd_entry_d (e r.graph) B q)
      (bx : Rd_entry_d B x k) (ok : ¬ W.mem (d x) Bad) :
      d x = ι (π (ft_class_l Z order gen r)) := by
    have ent := image_entry_iff_l d di fd (KP.exists_pair (ZF.modelsKP ze)) w.1
    apply Classical.byContradiction
    intro ne
    exact ok ((bad _).mpr ⟨(fd _ _).mpr ⟨_,(chart.collapse.bound_l bx).2,rfl⟩,
      d (e r.graph),(fd _ _).mpr ⟨_,(chart.quotient.bound_l rb).1,rfl⟩,d B,_,
      (ent _ _ _).mp rb,(ent _ _ _).mp bx,(read r _).mpr rfl,ne⟩)
  have clean : ¬ ∃ x, W.mem x Bad := by
    intro hex
    obtain ⟨u,hu,mins⟩ := KP.mem_minimal_exists_d (ZF.modelsKP w) hex
    obtain ⟨uu,v,hv,b,y,vb,bu,gy,ne⟩ := (bad u).mp hu
    obtain ⟨x,_,rfl⟩ := (fd _ _).mp uu
    obtain ⟨t,ht,rfl⟩ := (fd _ _).mp hv
    obtain ⟨r,hR,hf,rfl⟩ := fe_allowed_rep_l Z ze.1 e inj full hH chart.allowed ht
    have br : Fe_bounded_d Z X r := ⟨hR,hf⟩
    obtain ⟨s,B,rb,se,rfl⟩ := image_entry_pull_l (ZF.modelsKP ze) w.1 d di fd vb
    obtain rfl := di se
    have bx := (image_entry_iff_l d di fd (KP.exists_pair (ZF.modelsKP ze)) w.1 _ _ _).mpr bu
    have hb := (chart.quotient.bound_l rb).2
    have hx := (chart.collapse.bound_l bx).2
    obtain rfl := (read r y).mp gy
    apply ne
    apply w.1.eq_of_same_members
    intro z
    rw [fd,fi]
    constructor
    · rintro ⟨y,yx,rfl⟩
      obtain ⟨v,D,hv,_,vd,dy,sel⟩ := chart.down _ _ _ ht hb hx rb bx _ yx
      obtain ⟨s,hs,fs,rfl⟩ := fe_allowed_rep_l Z ze.1 e inj full hH chart.allowed hv
      have sr := (atom s r ⟨hs,fs⟩ br).mp sel
      exact ⟨_,(iso.mem _ _).mp sr,(detect s vd dy
        (fun h => mins _ h ((fd _ _).mpr ⟨_,yx,rfl⟩))).symm⟩
    · rintro ⟨y,yx,rfl⟩
      have rY : N.mem (π (ft_class_l Z order gen r)) Y :=
        iso.image ▸ (iso.mem _ _).mp (source r br)
      obtain ⟨v,vp,rfl⟩ := iso.onto _ (tr _ rY y yx)
      obtain ⟨s,sv,fn⟩ := (mem_image_iff Z order gen img).mp vp
      have bs : Fe_bounded_d Z X s := ⟨closed s fn,fn0_of_function_l (ZF.modelsKP Z) fn⟩
      have hs := (fe_allowed_read_l Z.1 ze.1 e inj full hH chart.allowed s.graph).mpr
        ⟨bs.1,_,s.generic,bs.2⟩
      obtain ⟨D,hd,sd⟩ := chart.quotient.2.1 _ hs
      obtain ⟨t,ht',dt⟩ := chart.collapse.2.1 _ hd
      have sel := (atom s r bs br).mpr (by rw [sv]; exact (iso.mem _ _).mpr yx)
      have tx := chart.up _ _ _ _ _ _ ht hb hx hs hd ht' rb bx sd dt sel
      exact ⟨t,tx,(detect s sd dt (fun h => mins _ h ((fd _ _).mpr ⟨_,tx,rfl⟩))).trans
        (congrArg (fun b => ι (π b)) sv)⟩
  obtain ⟨B,_,fb,ba⟩ := chart.reads
  obtain ⟨r,_,_,eq⟩ := fe_allowed_rep_l Z ze.1 e inj full hH chart.allowed
    (chart.quotient.bound_l fb).1
  exact ⟨r,inj eq,detect r (eq.symm ▸ fb) ba (fun h => clean ⟨_,h⟩)⟩

end UltimateL.Seed

namespace UltimateL.Seed
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.CollapseTrace
universe u v w z
variable {M : Structure.{u}} {N : Structure.{v}} {E : Structure.{w}} {W : Structure.{z}}

variable {P : M.Domain} (w : W.Models ZF)
  {ι : N.Domain → W.Domain} (ii : Function.Injective ι)
  (fi : ∀ x y, W.mem y (ι x) ↔ ∃ t, N.mem t x ∧ ι t = y)
variable {R X T : M.Domain} {j : M.Domain → N.Domain} (el : Pe_d (M := M) (N := N) j) (n : N.Models KP) (Z : M.Models ZF)
  (order : OrderGraph M P R) (gen : Generic_d M P R P (Induced M N j P))
  {e : M.Domain → E.Domain} {H A q C U k a : E.Domain}
  (ze : E.Models ZF) (inj : Function.Injective e)
  (full : ∀ x y, E.mem y (e x) ↔ ∃ z, M.mem z x ∧ e z = y)
  (hH : ∀ y, E.mem y H ↔ ∃ b, Induced M N j P b ∧ e b = y)
  {d : E.Domain → W.Domain} (di : Function.Injective d)
  (fd : ∀ x y, W.mem y (d x) ↔ ∃ t, E.mem t x ∧ d t = y)


local notation "I" => kp_pair_l (ZF.modelsKP Z)
local notation "G" => Induced M N j P
local notation "F" => ft_structure_l Z order gen
include ze inj full hH gen w ii fi di fd

/-- Specialization to the true induced generic and to the actual raw
factor. Only the commuting graph in W is needed; no external induction. -/
theorem graph_chart_agrees
    (selects : ∀ s r : Ft_rep_m I G, Fe_bounded_d Z X s → Fe_bounded_d Z X r →
      (Fe_selected_d H (e T) (e s.graph) (e r.graph) ↔ Ft_mem_d I s r))
    {f : M.Domain} (chart : Chart (e X) H (e T) (e f) A C q U k a)
    {p : (F).Domain} (img : Ft_image_d Z order gen X p)
    (closed : ∀ r : Ft_rep_m I G, M.IsSetFunctionFromTo I r.graph r.condition X →
      M.mem r.graph X)
    (iso : IsoBelow F N p (j X) (factor el n Z order gen))
    (tr : N.TransitiveSet (j X))
    {σ : W.Domain} (graph : ∀ x y, Rd_entry_d (d (e x)) y σ ↔ y = ι (j x)) :
    ∃ r : Ft_rep_m I G, r.graph = f ∧ d a = ι (value el (ZF.modelsKP Z) n r) := by
  have read (r : Ft_rep_m I G) (y : W.Domain) :
      GraphSeed_d σ (d (e r.graph)) y ↔ y = ι (factor el n Z order gen (ft_class_l Z order gen r)) := by
    rw [factor_class el n Z order gen r]
    exact graph_seed el (ZF.modelsKP Z) n w (di.comp inj) (image_full_comp_l e d full fd)
      ii fi graph r y
  obtain ⟨r,eq,same⟩ := internal_chart_agrees w fi Z order gen ze inj full hH di fd
    selects chart img closed iso tr read
  rw [factor_class el n Z order gen r] at same
  exact ⟨r,eq,same⟩

end UltimateL.Seed
