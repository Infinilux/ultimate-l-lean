import UltimateL_WoodinSteelSharpHomogeneous
import UltimateL_WoodinSteelSharpRelativeMeasure
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable
import YesMetaZFC.Model.Forcing.Ground.TreeShift
/-! All actual real-set-valued types indexed by finite ordinal tuples can be
homogenized at all finite arities in one measure-one set. The type assignment
belongs to the inner model; the normal measure need not. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (e : FullMap N M)
local_alias "K₀" => ZF.modelsKP W
local_alias "J" => kp_pair_l K₀
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_option maxHeartbeats 3000000 in
theorem word_addresses {w R θ κ Q G S F : N.Domain}
    (real : Baire_d J w R) (th : Theta J R θ) (inf : N.IsInfiniteCardinal J w κ)
    (rw : RankedWadge (D:=N) w R Q θ G) (ws : Fseq_space_d J w κ S) (fn : N.IsSetFunctionFromTo J F S Q) :
    ∃ P V, N.IsCartesianProduct J P θ θ ∧ N.IsSetFunctionFromTo J V S P ∧
      ∀ {s t A B p q}, Rd_entry_d s A F → Rd_entry_d t B F → Rd_entry_d s p V → Rd_entry_d t q V → (p=q ↔ A=B) := by
  obtainₛ u₀,id := ⟪idₛ(κ)⟫ using J
  obtain ⟨u,uf⟩ := ZF.fseq_bound_l J W real.1 inf ⟨u₀,id.1⟩ ws
  obtain ⟨A₀,az⟩ := KP.exists_empty K₀
  have aq := (rw.1 A₀).mpr (fun x xa => (az x xa).elim)
  obtainₛ (point) F',ft,read := ⟪i ∈ κ ↦ A ∈ Q | (∃ s ∈ S, rd_entry0_sat_l(s,i,u) ∧ rd_entry0_sat_l(s,A,F))
    ∨ (A = A₀ ∧ ¬ (∃ s ∈ S, rd_entry0_sat_l(s,i,u)))⟫ using J
  case value =>
    intro i _
    by_cases h : ∃ s, N.mem s S ∧ Rd_entry_d s i u
    · obtain ⟨s,ss,si⟩ := h
      obtain ⟨A,ar,sa⟩ := fn.2.2 s ss
      refine ⟨A,ar,.inl ⟨s,ss,si,sa⟩,?_⟩
      intro B hb
      rcases hb with ⟨t,_,ti,tb⟩|⟨_,no⟩
      · obtain rfl := uf.2 s t i si ti
        exact fn.1.2 _ _ _ sa tb
      · exact (no ⟨s,ss,si⟩).elim
    · exact ⟨A₀,aq,.inr ⟨rfl,h⟩,fun B hb => hb.elim (fun ⟨s,ss,si,_⟩ => (h ⟨s,ss,si⟩).elim)
        (fun p => p.1.symm)⟩
  obtain ⟨P,V,product,vf,labels⟩ := wellordered_real_set_addresses W real th inf.1.1 rw ft
  obtain ⟨A,af,comp⟩ := ZF.exists_compositionFunction W J uf.1 vf
  refine ⟨P,A,product,af,?_⟩
  intro s t B C p q sb tc sp tq
  obtain ⟨ss,i,si,ip⟩ := (comp _ _).mp sp
  obtain ⟨ts,j,tj,jq⟩ := (comp _ _).mp tq
  exact labels ((read i B).mpr ⟨uf.1.output_mem_of_pairMember si,.inl ⟨s,ss,si,sb⟩⟩)
    ((read j C).mpr ⟨uf.1.output_mem_of_pairMember tj,.inl ⟨t,ts,tj,tc⟩⟩) ip jq

include Z in
set_option maxHeartbeats 3400000 in
theorem real_type_rows_homogeneous {w R θ κ Q G S F : N.Domain} {U : M.Domain}
    (real : Baire_d J w R) (th : Theta J R θ) (inf : N.IsInfiniteCardinal J w κ)
    (rw : RankedWadge (D:=N) w R Q θ G) (ws : Fseq_space_d J w κ S) (fn : N.IsSetFunctionFromTo J F S Q)
    (wk : N.mem w κ) (tk : N.mem θ κ) (measure : Nm_measure_d (M:=M) (e.map κ) U) :
    ∃ H, M.mem H U ∧ ∀ n, M.mem n (e.map w) → ∀ s t, Fn0_d n H s → Fn0_d n H t →
      M.IsIncreasingOrdinalSequence I s n → M.IsIncreasingOrdinalSequence I t n →
      ∀ A B, Rd_entry_d s A (e.map F) → Rd_entry_d t B (e.map F) → A=B := by
  obtain ⟨P,V,product,vf,labels⟩ := word_addresses W real th inf rw ws fn
  have ok := (KP.kp_ord_image_l K₀ K e.map e.inj e.full).mp inf.1.1
  have hw := image_omega_kp_l e.map e.inj e.full W K real.1
  have ws' := image_fseq_l W Z e.map e.inj e.full real.1 hw ws
  have vp := KP.kp_function_from_to_image_l K₀ K e.map e.inj e.full vf
  have ent := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K₀) Z.1
  have prod := image_product_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full product
  obtain ⟨μ,mk,mi,ts,ts'⟩ := ZF.common_cardinal_l I Z ok (e.mem.mpr wk) (e.mem.mpr tk) (e.mem.mpr tk)
  obtain ⟨H,hu,hom⟩ := homogeneous_small_colors Z hw ok measure ws' mi mk
    (ZF.infinite_product_l I Z hw mi ts ts' prod) vp
  refine ⟨H,hu,?_⟩
  intro n nw s t sh th' si ti A B sa tb
  have fp := KP.kp_function_from_to_image_l K₀ K e.map e.inj e.full fn
  obtain ⟨s₀,ss,rfl⟩ := (e.full S s).mp (fp.input_mem_of_pairMember sa)
  obtain ⟨t₀,ts₀,rfl⟩ := (e.full S t).mp (fp.input_mem_of_pairMember tb)
  obtain ⟨A₀,_,rfl⟩ := (e.full Q A).mp (fp.output_mem_of_pairMember sa)
  obtain ⟨B₀,_,rfl⟩ := (e.full Q B).mp (fp.output_mem_of_pairMember tb)
  obtain ⟨p,_,sp⟩ := vf.2.2 s₀ ss
  obtain ⟨q,_,tq⟩ := vf.2.2 t₀ ts₀
  have eq := hom n nw _ _ sh th' si ti _ _ ((ent _ _ _).mp sp) ((ent _ _ _).mp tq)
  exact congrArg e.map ((labels ((ent _ _ _).mpr sa) ((ent _ _ _).mpr tb) sp tq).mp (e.inj eq))

#print axioms real_type_rows_homogeneous
end UltimateL.Intro.RankMarker.SteelCaseTwo
