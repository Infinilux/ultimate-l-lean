import UltimateL_PrelimGraphCollapse

/-! # Claims 2.17.1–2 without external well-foundedness
In the full branch the two copies of the cut must literally agree
in the common universe. In the countable branch no such assumption
is made. The uncollapse graph is always a set of that universe.
-/
namespace UltimateL.Seed
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.CollapseTrace
universe u v w z
variable {M : Structure.{u}} {N : Structure.{v}} {E : Structure.{w}} {W : Structure.{z}}
  {P R V X H δ θ ω T : M.Domain}
  {j : M.Domain → N.Domain} (el : Pe_d (M := M) (N := N) j)
  (n : N.Models KP) (zC : M.Models ZFC)
  (order : OrderGraph M P R) (g : Generic_d M P R P (Induced M N j P))
  {e : M.Domain → E.Domain} {A q B L U f : E.Domain}
local notation "Z" => ZFC.models_zf_l zC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))
local notation "F" => ft_structure_l (ZFC.models_zf_l zC) order g
local notation "K" => factor el n (ZFC.models_zf_l zC) order g

variable (zE : E.Models ZF) (ei : Function.Injective e)
    (ef : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (w : W.Models ZF) (ι : N.Domain → W.Domain)
    (fi : ∀ a y, W.mem y (ι a) ↔ ∃ t, N.mem t a ∧ ι t = y)
    (d : E.Domain → W.Domain) (di : Function.Injective d)
    (fd : ∀ a y, W.mem y (d a) ↔ ∃ t, E.mem t a ∧ d t = y)
    {p : (ft_structure_l (ZFC.models_zf_l zC) order g).Domain}


include zE ei ef fd
theorem graph_table_range {S : M.Domain} (ds : Induced M N j P H) (un : M.IsUnionOf S H)
    (lim : M.IsLimitOrdinal θ) (rX : V_d I θ X) (tX : M.mem T X) (hX : M.mem H X)
    (h : Charts Z order g e X A q B L p)
    (col : IsoBelow F N p (j X) K) (iso : Wc_iso_d B L U f)
    (comp : ∀ {a x}, Fe_collapse_d Z order g e X q f a x → d x = ι (K a)) :
    ∃ a b D, d a = ι (j T) ∧ Fn0_d (e T) U b ∧
      (∀ x y, Rd_entry_d (e x) y b → d y = ι (j x)) ∧
      (∀ z, W.mem z (d D) ↔ ∃ x, M.mem x T ∧ ι (j x) = z) := by
  obtain ⟨b, fn, values⟩ := ct_constant_table_l zC order g e zE ei ef lim rX
    tX hX ds un h.quot iso
  have agree (x y) (xy : Rd_entry_d (e x) y b) : d y = ι (j x) := by
    obtain ⟨r, ir, ry⟩ := values x y xy
    rw [comp ry,
      factor_image el n Z order g ir]
  obtain ⟨r, ir⟩ := ft_image_total_l Z order g T
  have rp : (F).mem r p := (col.mem _ _).mpr (by
    rw [factor_image el n Z order g ir, col.image]
    exact (mem_iff el _ _).mp tX)
  obtain ⟨C, hc, rc⟩ := h.forward _ rp
  obtain ⟨a, _, ca⟩ := iso.function.2.1 C hc
  have da := comp (a := r) (x := a) ⟨C,rc,ca⟩
  rw [factor_image el n Z order g ir] at da
  obtainₛ D, read := ⟪y ∈ U | ∃ t, Rd_entry_d(t,y,b)⟫
  refine ⟨a,b,D,da,fn,agree,?_⟩
  intro z
  rw [fd]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨_, t, ty⟩ := (read y).mp hy
    obtain ⟨x, xt, rfl⟩ := (ef T t).mp (fn.bound_l ty).1
    exact ⟨x,xt,(agree _ _ ty).symm⟩
  · rintro ⟨x,xt,rfl⟩
    obtain ⟨y,yu,xy⟩ := fn.2.1 _ ((ef T _).mpr ⟨x,xt,rfl⟩)
    exact ⟨y,(read y).mpr ⟨yu,_,xy⟩,agree _ _ xy⟩

/-- The information obtained from the two alternatives in Claim 2.17.2,
stated once for all ranks. In particular this does not assume that the
restricted collapse or its range is already coded in the extension. -/
def GraphAlternatives (l : M.Domain → W.Domain) (τ : N.Domain → W.Domain) (ω δ V P : M.Domain) : Prop :=
  (Ft_carrier_d I ω V P ∧ l δ = τ (j δ) ∧
    ∀ x, ∃ Y, N.mem x (j Y) ∧ Small n (j δ) (j Y)) ∨
  (Ct_carrier_d I ω V P ∧ ∀ x, Coded M N j δ x)

omit zE ei ef fd in
include el in
theorem graph_covers {l : M.Domain → W.Domain} (branches : GraphAlternatives (j := j) n zC l ι ω δ V P) (x : N.Domain) :
    ∃ T, N.mem x (j T) := by
  rcases branches with ⟨_, _, cover⟩ | ⟨_, code⟩
  · obtain ⟨T, xt, _⟩ := cover x
    exact ⟨T, xt⟩
  · obtain ⟨_, _, F₀, _, _, _, i, _, _, _, _, _, p, ⟨_,t,_,ht,hp⟩, pf⟩ := code x
    obtain ⟨S, un⟩ := KP.exists_union (ZF.modelsKP Z) F₀
    obtain ⟨T, un'⟩ := KP.exists_union (ZF.modelsKP Z) S
    exact ⟨T, ((union_iff el _ _).mp un' x).mpr
      ⟨t, ((union_iff el _ _).mp un t).mpr
        ⟨p, pf, (hp t).mpr (Or.inr rfl)⟩, (ht x).mpr (Or.inr rfl)⟩⟩

variable (hw : M.IsOmega ω) (wδ : M.mem ω δ)
    (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))) δ)
    (strong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))) δ)
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))) δ V)
    (ii : Function.Injective ι)
    (branches : GraphAlternatives (j := j) n zC (fun x => d (e x)) ι ω δ V P)
    {σ : W.Domain} (graph : ∀ x y, Rd_entry_d (d (e x)) y σ ↔ y = ι (j x))
    {J : E.Domain}
    (filterSet : ∀ y, E.mem y J ↔ ∃ a, Induced M N j P a ∧ e a = y)
include order g el hw wδ reg strong rank branches w ii fi di graph filterSet

/-- The internal table exists on every T, even when T itself is not transitive. -/
theorem graph_restriction (T : M.Domain) :
    ∃ a b D U, d a = ι (j T) ∧ Fn0_d (e T) U b ∧
      (∀ x y, Rd_entry_d (e x) y b → d y = ι (j x)) ∧
      (∀ z, W.mem z (d D) ↔ ∃ x, M.mem x T ∧ ι (j x) = z) := by
  obtain ⟨B₀, pair⟩ := KP.exists_pair (ZF.modelsKP Z) δ T
  obtain ⟨θ₀, X₀, regular, _, rX, bx⟩ := ZFC.v_regular_cover_l I zC hw B₀
  have tr := v_transitive_l I rX
  have tx := tr B₀ bx T ((pair T).mpr (Or.inr rfl))
  have above := ZF.v_ordinal_height_l Z rX reg.isCardinal.1
    (tr B₀ bx δ ((pair δ).mpr (Or.inl rfl)))
  have car : Ft_refines_d I ω V P := by
    rcases branches with ⟨full,_⟩ | ⟨cnt,_⟩
    · exact Ft_carrier_d.refines_l I full
    · exact Ct_carrier_d.refines_l I cnt
  obtain ⟨D₀, gd⟩ := g.inhabited
  obtain ⟨s₀, su⟩ := KP.exists_union (ZF.modelsKP Z) D₀
  have dx := ZF.v_mono_l I Z rank rX (regular.isCardinal.1.transitive.memberSubset above)
    _ (car.valid _ (g.proper _ gd).1).1
  obtain ⟨A₀,q₀,C₀,L₀,qu⟩ := fe_quotient_exists_l Z zE e ei ef order g filterSet X₀
  obtain ⟨p₀,img⟩ := ft_image_total_l Z order g X₀
  have closed := regular_graph Z g zC hw wδ reg strong rank car above regular rX
  have ch := charts Z order g qu closed img
  have col : IsoBelow F N p₀ (j X₀) K := by
    rcases branches with ⟨full,height,cover⟩ | ⟨cnt,code⟩
    · exact graph_full_iso el n w (di.comp ei) (image_full_comp_l e d ef fd)
        ii fi graph zC hw reg.isLimitOrdinal rank full order g height reg.isCardinal img
        (fun x _ => cover x)
    · exact countable_iso el n zC hw reg.isLimitOrdinal rank cnt order g img (fun x _ => code x)
  have read (r : Ft_rep_m I (Induced M N j P)) (y : W.Domain) :
      GraphSeed_d σ (d (e r.graph)) y ↔ y = ι (K (ft_class_l Z order g r)) := by
    rw [factor_class el n Z order g r]
    exact graph_seed el (ZF.modelsKP Z) n w (di.comp ei) (image_full_comp_l e d ef fd)
      ii fi graph r y
  have tr' := transitive_map el tr
  obtain ⟨U₀,f₀,iso⟩ := graph_internal_collapse Z order g w fi zE di fd ch col tr' read n.1
  obtain ⟨a,b,D,ok⟩ := graph_table_range el n zC order g zE ei ef ι d fd
    gd su regular.isLimitOrdinal rX tx dx ch col iso
    (fun h => graph_collapse_agrees Z order g w fi zE di fd ch col tr' read
      ei ef filterSet closed img iso h)
  exact ⟨a,b,D,U₀,ok⟩

theorem graph_ambient_in_extension (x : N.Domain) : ∃ y, d y = ι x := by
  obtain ⟨T,xt⟩ := graph_covers el n zC ι branches x
  obtain ⟨a,_,_,_,eq,_⟩ := graph_restriction el n zC order g zE ei ef w ι fi d di fd hw wδ reg
    strong rank ii branches graph filterSet T
  have mem : W.mem (ι x) (d a) := eq.symm ▸ (fi _ _).mpr ⟨x,xt,rfl⟩
  obtain ⟨y,_,hy⟩ := (fd a _).mp mem
  exact ⟨y,hy⟩

end UltimateL.Seed
