import UltimateL_WoodinGHHfPoint

/-! A bit for each edge gives a word for each row. Least ordinal selection
chooses row numbers, with no choice hypothesis on finite or countable families. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

open Pmax
variable {o d x y z u v h f g j i k l m n p s r E H R A U V D L G P : M.Domain}

variable (hw : M.IsOmega w) (space : Fseq_space_d J w w T) (num : Gs_index_d w T E)
    (ow : M.mem o w) (dw : M.mem d w) (ne : o ≠ d)

theorem gh_hf_bits (ow : M.mem o w) (dw : M.mem d w) (ne : o ≠ d)
    (L A : M.Domain) :
    ∃ f, M.IsSetFunctionFromTo J f L w ∧ ∀ i, M.mem i L → (M.mem i A ↔ Rd_entry_d i o f) := by
  obtainₛ (point) f,ff,eq := ⟪i ∈ L ↦ v ∈ w |
    (i ∈ A ∧ GhEqual(v,o)) ∨
    (i ∉ A ∧ GhEqual(v,d))⟫ using J
  case value =>
    intro i _
    by_cases ia : M.mem i A
    · exact ⟨o,ow,.inl ⟨ia,rfl⟩,fun _ h => (h.resolve_right fun a => a.1 ia).2.symm⟩
    exact ⟨d,dw,.inr ⟨ia,rfl⟩,fun _ h => (h.resolve_left fun a => ia a.1).2.symm⟩
  exact ⟨f,ff,fun i il => ⟨fun ia => (eq i o).mpr ⟨il,.inl ⟨ia,rfl⟩⟩,
    fun io => (((eq i o).mp io).2.resolve_right fun v => ne v.2).1⟩⟩

include space num ow dw ne in
theorem gh_hf_make_row (lw : M.mem l w) (fn : Fn0_d l B h) (y : M.Domain) :
    ∃ p, M.mem p w ∧ GhHfRow T E B o l h y p := by
  obtainₛ A,row := ⟪j ∈ l | ∃ z ∈ y, rd_entry0_sat_l(j,z,h)⟫
  obtain ⟨t,ft,bits⟩ := gh_hf_bits Z ow dw ne l A
  have tt := (space t).mpr ⟨l,lw,ft⟩
  obtain ⟨p,pw,tp⟩ := num.1.2.1 t tt
  refine ⟨p,pw,t,tt,tp,fun j jl z _ jz => ?_⟩
  refine Iff.trans ?_ (bits j jl)
  constructor
  · exact fun zy => (row j).mpr ⟨jl,z,zy,jz⟩
  intro ja
  obtain ⟨_,v,vy,jv⟩ := (row j).mp ja
  exact (fn0_function_l K fn).1.2 j v z jv jz ▸ vy

include hw space num ow dw ne in
theorem gh_hf_make_run (lw : M.mem l w) (fn : Fn0_d l B h)
    (full : ∀ i y, Rd_entry_d i y h → ∀ z, M.mem z y → ∃ j, M.mem j l ∧ Rd_entry_d j z h) :
    ∃ s, M.mem s T ∧ GhHfRun w T E B o s l h := by
  obtainₛ G,_rel,edge := ⟪i,p ∈ w | ∃ y ∈ B, rd_entry0_sat_l(i,y,h) ∧ GhHfRow(T,E,B,o,l,h,y,p)⟫ using J
  have total i (il : M.mem i l) : ∃ p, M.mem p w ∧ Rd_entry_d i p G := by
    obtain ⟨y,yb,iy⟩ := fn.2.1 i il
    obtain ⟨p,pw,row⟩ := gh_hf_make_row Z space num ow dw ne lw fn y
    exact ⟨p,pw,(edge i p).mpr ⟨(hw.isOrdinal K).transitive l lw i il,pw,y,yb,iy,row⟩⟩
  obtain ⟨s,sf,read⟩ := gh_play_choice Z (hw.isOrdinal K) ⟨o,ow⟩ l total
  refine ⟨s,(space s).mpr ⟨l,lw,fn0_function_l K sf⟩,sf,fn,fun i il y _ iy => ⟨full i y iy,?_⟩⟩
  intro p _ ip
  obtain ⟨_,_,z,_,iz,row⟩ := (edge i p).mp (read i il p ip)
  exact (fn0_function_l K fn).1.2 i z y iz iy ▸ row

#print axioms gh_hf_bits
#print axioms gh_hf_make_row
#print axioms gh_hf_make_run
end UltimateL.Intro.RankMarker
