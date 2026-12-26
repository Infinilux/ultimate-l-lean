import UltimateL_WoodinGHNormRetag
import UltimateL_WoodinGHFiniteModulus

/-! A controlled coordinate swap. The gate is a single digit lying in
a native set, hence is clopen. If the two transposed digits at the gate
are in that set, the entire map is an involution. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2200000

set_predicate GhNormSwapGate / ghNormSwapGate_m (j C x) in M using J :=
  ⟪∃ d ∈ C, rd_entry0_sat_l(j,d,x)⟫

set_predicate GhNormControlledSwap / ghNormControlledSwap_m (w a b j C x y) in M using J,Z.1 :=
  ⟪(GhNormSwapGate(j,C,x) ∧ GhNormSwapReal(w,a,b,x,y)) ∨
    (¬ GhNormSwapGate(j,C,x) ∧ ghNormSwapEq(x,y))⟫

theorem gh_norm_swap_gate_preserved {w a b j C x y : M.Domain}
    (af : Fn0_d w w a) (bf : Fn0_d w w b) (xf : Fn0_d w w x)
    (jw : M.mem j w)
    (aC : ∀ d, Rd_entry_d j d a → M.mem d C)
    (bC : ∀ d, Rd_entry_d j d b → M.mem d C)
    (h : GhNormSwapReal (M:=M) w a b x y)
    (gate : GhNormSwapGate (M:=M) j C x) : GhNormSwapGate (M:=M) j C y := by
  obtain ⟨d,dc,jd⟩ := gate
  obtain ⟨A,aw,ja⟩ := af.2.1 j jw
  obtain ⟨B,bw,jb⟩ := bf.2.1 j jw
  obtain ⟨e,ew,v,_⟩ := gh_norm_swap_value aw bw (xf.bound_l jd).2
  have ey := (h.2 j jw e ew).mpr ⟨A,B,d,ja,jb,jd,v⟩
  have ec : M.mem e C := by
    rcases v with ⟨_,eq⟩|⟨_,_,eq⟩|⟨_,_,eq⟩
    · exact eq.symm ▸ bC B jb
    · exact eq.symm ▸ aC A ja
    · exact eq.symm ▸ dc
  exact ⟨e,ec,ey⟩

include Z in
theorem gh_norm_control_symm {w a b j C x y : M.Domain}
    (af : Fn0_d w w a) (bf : Fn0_d w w b) (xf : Fn0_d w w x)
    (jw : M.mem j w)
    (aC : ∀ d, Rd_entry_d j d a → M.mem d C)
    (bC : ∀ d, Rd_entry_d j d b → M.mem d C)
    (h : GhNormControlledSwap (M:=M) w a b j C x y) :
    GhNormControlledSwap (M:=M) w a b j C y x := by
  rcases h with ⟨gate,sw⟩|⟨nogate,rfl⟩
  · exact .inl ⟨gh_norm_swap_gate_preserved af bf xf jw aC bC sw gate,
      gh_norm_swap_real_symm Z af bf xf sw⟩
  · exact .inr ⟨nogate,rfl⟩

include Z in
theorem gh_norm_controlled_swap_map {w R a b j C : M.Domain}
    (real : Baire_d J w R) (ar : M.mem a R) (br : M.mem b R) (jw : M.mem j w) :
    ∃ h, Map (M:=M) w R h ∧ ∀ x y, Rd_entry_d x y h ↔
      M.mem x R ∧ M.mem y R ∧ GhNormControlledSwap (M:=M) w a b j C x y := by
  have rf x (xr : M.mem x R) := fn0_of_function_l K ((real.2 x).mp xr)
  have fr x (xf : Fn0_d w w x) := (real.2 x).mpr (fn0_function_l K xf)
  have af := rf a ar
  have bf := rf b br
  obtainₛ (point) h,hf,read := ⟪x ∈ R ↦ y ∈ R | GhNormControlledSwap(w,a,b,j,C,x,y)⟫ using J
  case value =>
    intro x xr
    by_cases g : GhNormSwapGate (M:=M) j C x
    · obtain ⟨y,hy⟩ := gh_norm_swap_real_exists Z af bf (rf x xr)
      refine ⟨y,fr y hy.1,.inl ⟨g,hy⟩,?_⟩
      rintro z (⟨_,sz⟩|⟨ng,_⟩)
      · exact gh_norm_swap_real_unique Z hy sz
      · exact (ng g).elim
    · refine ⟨x,xr,.inr ⟨g,rfl⟩,?_⟩
      rintro y (⟨gy,_⟩|⟨_,eq⟩)
      · exact (g gy).elim
      · exact eq
  have law x y : Rd_entry_d x y h ↔ M.mem x R ∧ M.mem y R ∧ GhNormControlledSwap (M:=M) w a b j C x y := by
    constructor
    · intro xy
      exact ⟨(hf.input_mem_of_pairMember xy),hf.output_mem_of_pairMember xy,((read x y).mp xy).2⟩
    · rintro ⟨xr,_,hx⟩
      exact (read x y).mpr ⟨xr,hx⟩
  refine ⟨h,⟨fn0_of_function_l K hf,?_⟩,law⟩
  intro x xr y yr xy i iw
  obtain ⟨n,ni,nw⟩ := real.1.1.2 i iw
  obtain ⟨m,mj,mw⟩ := real.1.1.2 j jw
  obtain ⟨k,kw,nk,mk⟩ := gh_max_nat Z (real.1.isOrdinal K) nw mw
  refine ⟨k,kw,?_⟩
  intro u ur v vr uv near e ie
  have gate : GhNormSwapGate (M:=M) j C x ↔ GhNormSwapGate (M:=M) j C u := by
    constructor
    · rintro ⟨d,dc,jd⟩
      exact ⟨d,dc,near j (mk j mj.predecessor_mem) d jd⟩
    · rintro ⟨d,dc,jd⟩
      obtain ⟨q,_,jq⟩ := (rf x xr).2.1 j jw
      have eq := (fn0_function_l K (rf u ur)).1.2 j q d (near j (mk j mj.predecessor_mem) q jq) jd
      exact ⟨d,dc,eq ▸ jq⟩
  rcases ((law x y).mp xy).2.2 with ⟨gx,sx⟩|⟨ng,rfl⟩
  · rcases ((law u v).mp uv).2.2 with ⟨_,su⟩|⟨no,_⟩
    · obtain ⟨A,B,d,ia,ib,ix,swap⟩ := (sx.2 i iw e ((rf y yr).bound_l ie).2).mp ie
      exact (su.2 i iw e ((rf y yr).bound_l ie).2).mpr
        ⟨A,B,d,ia,ib,near i (nk i ni.predecessor_mem) d ix,swap⟩
    · exact (no (gate.mp gx)).elim
  · rcases ((law u v).mp uv).2.2 with ⟨g,_⟩|⟨_,rfl⟩
    · exact (ng (gate.mpr g)).elim
    · exact near i (nk i ni.predecessor_mem) e ie

#print axioms gh_norm_swap_gate_preserved
#print axioms gh_norm_control_symm
#print axioms gh_norm_controlled_swap_map
end UltimateL.Intro.RankMarker
