import UltimateL_WoodinSteelNamedSharpMeasure
import UltimateL_WoodinSteelSharpNativeBlueprint
import UltimateL_WoodinSteelSharpStretchRank
/-! An actual all-length marked diagram from the measurable of the comparison
universe, on the original real-set-complete Jensen stage and with C, ℝ and
every individual real among its names. No well-order of ℝ is used. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {N M : Structure.{0}} (W : N.Models ZF) (D : M.Models ZFDC) (e : FullMap N M)
local_alias "K₀" => ZF.modelsKP W
local_alias "J" => kp_pair_l K₀
local_alias "Z" => ZFDC.models_zf_l D
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include W in
private theorem adjoin_in_stage {X a b P : N.Domain} (tr : N.TransitiveSet X)
    {nx : Nonempty {x // N.mem x X}} (zX : (rt_model_l X nx).Models ZF)
    (ax : N.mem a X) (bx : N.mem b X) (ins : ∀ y, N.mem y P ↔ N.mem y a ∨ y=b) : N.mem P X := by
  let a' : (rt_model_l X nx).Domain := ⟨a,ax⟩
  let b' : (rt_model_l X nx).Domain := ⟨b,bx⟩
  obtainₛ Y,ad := ⟪a' ∪ {b'}⟫
  have eq : Y.val=P := W.1.eq_of_same_members _ _ (fun y => Iff.trans (by
    constructor
    · intro hy
      let v : (rt_model_l X nx).Domain := ⟨y,tr _ Y.property _ hy⟩
      exact ((ad v).mp hy).elim Or.inl (fun h => .inr (congrArg Subtype.val h))
    · rintro (ya|rfl)
      · exact (ad ⟨y,tr a ax y ya⟩).mpr (.inl ya)
      · exact (ad b').mpr (.inr rfl)) (ins y).symm)
  exact eq ▸ Y.property

structure NativeMarkedStretches (w R C S κ : N.Domain) where
  X : N.Domain
  c : N.Domain
  L : N.Domain
  B : N.Domain
  layer : Relative.Ja_value_d S κ X
  native : ∃ nx : Nonempty {x // N.mem x X}, (rt_model_l X nx).Models ZF ∧
    ∃ s : (rt_model_l X nx).Domain, s.val=S ∧ ∀ x : (rt_model_l X nx).Domain, La_d s x
  covers : ∀ A, N.MemberSubset A R → N.mem A X
  ords : ∀ a, N.mem a κ ↔ N.mem a X ∧ N.IsOrdinal a
  base : NamedBase (M:=N) C R B
  point : N.mem B X
  source : Smem_d J c X L
  U : M.Domain
  H : M.Domain
  g : M.Domain
  Cf : M.Domain
  Q : M.Domain
  Sf : M.Domain
  P : M.Domain
  Tf : M.Domain
  Bf : M.Domain
  A : M.Domain
  F : M.Domain
  Δ : M.Domain
  Cw : M.Domain
  Sw : M.Domain
  T : M.Domain
  Dw : M.Domain
  G : M.Domain
  measure : Nm_measure_d (M:=M) (e.map κ) U
  large : M.mem H U
  enum : M.IsSetBijectionFromTo I g (e.map κ) H
  inc : M.IsIncreasingOrdinalSequence I g (e.map κ)
  weak : Wsk_d I (e.map w) (e.map c) (e.map X) (e.map B) Cw Sw T Dw G
  family : Mc_family_d K (e.map w) (e.map κ) (e.map c) (e.map X) (e.map B) (e.map B) Cf Q Sf P Tf Bf A F
  ind : Mc_indiscernible_d I (e.map w) (e.map c) (e.map X) (e.map B) (e.map B) H
  blueprint : Bp_set_d I (e.map w) (e.map c) (e.map X) (e.map B) (e.map B) H Bf Δ
  long : ∀ α, M.IsOrdinal α →
    Bl_types_d Z (e.map w) (e.map B) α T (fun j => M.mem j Δ) ∧
    ∃ β, M.IsOrdinal β ∧ ∃ r : Bp_term_m I (e.map w) (e.map B) α T → {x // M.mem x β},
      ∀ s t, Bp_mem_d I (e.map w) (e.map B) α T Δ s t → M.mem (r s).val (r t).val

set_option maxHeartbeats 4500000 in
theorem measured_marked_native_stretches {w R C S θ κ : N.Domain}
    (real : Baire_d J w R) (cr : N.MemberSubset C R) (seed : Seed (M:=N) C R S)
    (whole : ∀ x, La_d (M:=N) S x) (rangeS : ∀ y, La_d (M:=M) (e.map S) y ↔ ∃ x,e.map x=y)
    (th : Theta J R θ) (ad : AD_d J) (minimum : ∀ Q, N.IsPowerSetOf Q R → InternalWadgeMinimal w R Q)
    (tk : N.mem θ κ) (meas : Measurable_d I (e.map κ)) : Nonempty (NativeMarkedStretches W D e w R C S κ) := by
  have ok := KP.kp_cardinal_reflect_l K₀ K e.map e.inj e.full meas.1
  obtain ⟨w',_,hw,wκ,_⟩ := meas.2
  obtain rfl := hw.eq_l Z.1 (image_omega_kp_l e.map e.inj e.full W K real.1)
  obtain ⟨U₀,ultra,np,cc,_⟩ := measurable_normal_l I D meas
  obtain ⟨_,X,_,_,_,lev,cut,nx,zX,build⟩ := measured_marked_native_stage W Z e real cr seed whole rangeS th
    ok.1 ad minimum tk (e.mem.mp wκ) (ZFDC.dc_l D hw) ultra np cc
  have all := native_real_in_stage_above_theta W real cr seed whole th (ok.1.transitive.memberSubset tk) lev
  have cx := all C cr
  have rx := all R (fun _ h => h)
  have tr := ja_transitive_l S (ZF.models_kpi_l W) seed.transitive lev
  obtainₛ id,ib := ⟪idₛ(R)⟫ using J
  obtain ⟨B₀,i₀,f,ff,fo⟩ := real_cover_insert W (a:=C) real ib.1.1 ib.2
  obtain ⟨B,i₁,h,hf,ho⟩ := real_cover_insert W (a:=R) real ff fo
  have bx := adjoin_in_stage W tr zX (adjoin_in_stage W tr zX rx cx i₀) rx i₁
  have base : NamedBase (M:=N) C R B := by
    intro y
    rw [i₁,i₀]
    exact or_assoc
  obtain ⟨c,L,src,rel⟩ := smdl_membership_l J W ⟨B,bx⟩
  have source : Smem_d J c X L := ⟨src,rel⟩
  have kx : N.MemberSubset κ X := fun a ak => ((cut a).mp ak).1
  obtain ⟨U,H,g,Cf,Q,Sf,P,Tf,Bf,A,F,Δ,mu,hu,en,inc,ind,family,bp⟩ :=
    measured_named_blueprint W D e real hf ho th ad minimum tk meas src (tr B bx) bx kx
  obtain ⟨Cw,Sw,T,Dw,G,weak⟩ := wsk_exists_l I Z hw (e.map c) (e.mem.mpr bx)
  have out := image_smem_l e.map e.inj e.full K₀ K source
  have ot := image_transitive_l e.map e.full tr
  have cap := mu.ultra.1.1 H hu
  have HX : M.MemberSubset H (e.map X) := by
    intro y yh
    obtain ⟨a,ak,rfl⟩ := (e.full κ y).mp (cap y yh)
    exact e.mem.mpr (kx a ak)
  have BX := ot (e.map B) (e.mem.mpr bx)
  refine ⟨⟨X,c,L,B,lev,⟨nx,zX,build⟩,all,cut,base,bx,source,U,H,g,Cf,Q,Sf,P,Tf,Bf,A,F,Δ,Cw,Sw,T,Dw,G,
    mu,hu,en,inc,weak,family,ind,bp,?_⟩⟩
  intro α oa
  exact ⟨bl_types_l Z hw meas.1.1 oa out ot weak BX HX cap family bp ind wκ en.1.1 inc,
    stretch_blueprint_rank Z hw (ZFDC.dc_l D hw) meas.1 wκ oa en.1.1 inc out ot weak BX HX cap family bp ind⟩

#print axioms measured_marked_native_stretches
end UltimateL.Intro.RankMarker.SteelCaseTwo
