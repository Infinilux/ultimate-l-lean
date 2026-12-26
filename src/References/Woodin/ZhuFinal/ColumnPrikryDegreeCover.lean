import ColumnPrikryGenericHit
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.HODSeat.UBScaleSource UltimateL.Sealing UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- The actual old real carrier is the union of the generic sequence of
relative degrees, without choosing real representatives. -/
theorem prikry_generic_degree_cover {w R S F X U P L : M.Domain} {G : M.Domain → Prop}
    (hw : M.IsOmega w) (space : Fseq_space_d J w X F)
    (rs : RelDegreeSpace R S X) (law : RelMartin R S X U)
    (ult : Maximal_d (ℳ:=M) X U)
    (O : Cond_order_d M P L P) (gen : Generic_d M P L P G)
    (pc : ∀ p,M.mem p P ↔ MathiasCondition Z w F X U p)
    (order : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ MathiasOrder p q) :
    let E := extension_l M Z P L P G
    ∃ (ZE : E.Models ZF) (e : FullMap M E) (h : E.Domain),
      E.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZE)) h (e.map w) (e.map X) ∧
      ∀ y,E.mem y (e.map R) ↔ ∃ i d,E.mem i (e.map w) ∧ Rd_entry_d i d h ∧ E.mem y d := by
  let E := extension_l M Z P L P G
  obtain ⟨ZE,e,h,hf,hits⟩ := prikry_generic_hits Z hw space ult O gen pc order
  refine ⟨ZE,e,h,hf,?_⟩
  intro y
  constructor
  · intro yr
    obtain ⟨a,ar,rfl⟩ := (e.full R y).mp yr
    obtainₛ A,aa := ⟪d ∈ X | a ∈ d⟫
    have au : M.mem A U := by
      refine (law A).mpr ⟨fun d da=>((aa d).mp da).1,a,ar,?_⟩
      intro x xr d ax deg
      exact (aa d).mpr ⟨(rs d).mpr ⟨x,xr,deg⟩,(deg a).mpr ⟨ar,ax⟩⟩
    obtain ⟨i,d,iw,da,id⟩ := hits A au
    exact ⟨e.map i,e.map d,e.mem.mpr iw,id,e.mem.mpr ((aa d).mp da).2⟩
  · rintro ⟨i,d,iw,id,yd⟩
    obtain ⟨d0,dx,rfl⟩ := (e.full X d).mp (hf.output_mem_of_pairMember id)
    obtain ⟨x,xr,deg⟩ := (rs d0).mp dx
    obtain ⟨a,ad,rfl⟩ := (e.full d0 y).mp yd
    exact e.mem.mpr ((deg a).mp ad).1

#print axioms prikry_generic_degree_cover
end UltimateL.RouteCol
