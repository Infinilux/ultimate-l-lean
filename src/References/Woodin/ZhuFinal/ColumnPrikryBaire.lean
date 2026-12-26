import ColumnNoNewCountedSubsets
import ColumnPrikryDegreeCover
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.HODSeat.UBScaleSource UltimateL.Sealing
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem no_new_subsets_ground_map {w F X U P L b : M.Domain} {G : M.Domain → Prop}
    (hw : M.IsOmega w) (dc : Dc_d J w) (space : Fseq_space_d J w X F)
    (ult : Maximal_d (ℳ:=M) X U) (cc : FilterZF.Cc_d w X U)
    (O : Cond_order_d M P L P) (gen : Generic_d M P L P G)
    (pc : ∀ p,M.mem p P ↔ MathiasCondition Z w F X U p)
    (order : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ MathiasOrder p q)
    (bg : G b)
    (e : FullMap M (extension_l M Z P L P G))
    (checks : ∀ a t,Check_d M b a t → Qval_d M P L P G t (e.map a)) :
    ∀ x,(extension_l M Z P L P G).MemberSubset x (e.map w) →
      ∃ A,M.MemberSubset A w ∧ e.map A=x := by
  intro x sub
  obtain ⟨v,vw,_,_⟩ := zf_check_l M Z (gen.proper b bg).1 w
  obtain ⟨t,_,tx⟩ := value_name_l x
  obtain ⟨A,a,As,ca,av⟩ := prikry_no_new_reals Z hw dc space ult cc O gen pc order bg vw (checks w v vw) tx sub
  exact ⟨A,As,qval_unique_l (checks A a ca) av⟩

theorem no_new_baire_of_bits {E : Structure.{0}} (ZE : E.Models ZF)
    (e : FullMap M E) {w R : M.Domain} (real : Baire_d J w R)
    (no : ∀ a,E.MemberSubset a (e.map w) → ∃ b,M.MemberSubset b w ∧ e.map b=a) :
    Baire_d (kp_pair_l (ZF.modelsKP ZE)) (e.map w) (e.map R) := by
  let KE := ZF.modelsKP ZE
  let JE := kp_pair_l KE
  have ew := image_omega_kp_l e.map e.inj e.full Z KE real.1
  refine ⟨ew,?_⟩
  intro x
  constructor
  · intro xr
    obtain ⟨r,rr,rfl⟩ := (e.full R x).mp xr
    exact image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full ((real.2 r).mp rr)
  · intro xf
    obtain ⟨P,prod⟩ := ZF.exists_cartesianProduct Z J w w
    have wc : M.CardinalLessOrEqual J w w := ZF.exists_inclusionInjection Z J (fun _ h=>h)
    have cnt := ZF.countable_product_l J Z real.1 wc wc prod
    have im := image_product_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full prod
    have sub : E.MemberSubset x (e.map P) := by
      intro q qx
      obtain ⟨i, j, ij⟩ := xf.1.1 q qx
      have ent : Rd_entry_d i j x := ⟨q,ij,qx⟩
      exact (im q).mpr ⟨i,xf.input_mem_of_pairMember ent,j,xf.output_mem_of_pairMember ent,ij⟩
    obtain ⟨a,_,rfl⟩ := no_new_counted_subsets Z ZE e no cnt x sub
    have f := (rq_fn_image_l Z ZE e.map e.inj e.full w w a).mpr (fn0_of_function_l KE xf)
    exact e.mem.mpr ((real.2 a).mpr (fn0_function_l K f))

#print axioms no_new_subsets_ground_map
#print axioms no_new_baire_of_bits
end UltimateL.RouteCol
