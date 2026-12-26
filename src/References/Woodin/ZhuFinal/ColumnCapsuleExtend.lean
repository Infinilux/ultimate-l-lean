import ColumnCapsuleTruth
import YesMetaZFC.SetTheory.Descriptive.RealPair.Finite
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem vp_digit_tag {w J t : M.Domain} (digits : Npair_d I w J) (tw : M.mem t w) :
    ∃g,M.IsSetInjectionFromTo I g w w∧∀a b,Rd_entry_d a b g↔Np_d I J t a b := by
  let ρ : Env M 2 := ⟨fun i=>[t,J].get i,fun _=>t⟩
  let φ : BinarySchema 2 := ⟨closedₛ np_m (𝒞:=kpair_convention_l) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  have sat a b : φ.denote ρ a b↔Np_d I J t a b := readₛ np_sat_l I ..
  obtain ⟨g,gf,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source:=w) (target:=w)
    (fun a aw=>by obtain ⟨b,_,h⟩ := np_total_l I digits tw aw; exact ⟨b,(sat a b).mpr h⟩)
    (fun a _ b c h h'=>np_unique_l I digits ((sat a b).mp h) ((sat a c).mp h'))
    (fun a b _ h=>(np_type_l I digits ((sat a b).mp h)).2.2)
  have spec a b : Rd_entry_d a b g↔Np_d I J t a b :=
    ((read a b).trans (and_congr_right fun _=>sat a b)).trans
      ⟨And.right,fun h=>⟨(np_type_l I digits h).2.1,h⟩⟩
  exact ⟨g,⟨gf,fun a b c h h'=>(np_injective_l I digits ((spec a c).mp h) ((spec b c).mp h')).2⟩,spec⟩

set_predicate VpNameExtend / vpNameExtend_m (T F G a b) in M using Z.1 :=
  ⟪(a∈T∧rd_entry0_sat_l(a,b,F))∨(¬ a∈T∧rd_entry0_sat_l(a,b,G))⟫

/-- An arbitrary old counted marker diagram is literally retained,
using a disjoint second column of natural labels for new objects. -/
theorem vp_extend_injection {w J T B F Q t u : M.Domain}
    (digits : Npair_d I w J) (_tw : M.mem t w) (uw : M.mem u w) (ne : t≠u)
    (sub : M.MemberSubset T B) (fn : M.IsSetInjectionFromTo I F T w)
    (oldtag : ∀a b,Rd_entry_d a b F→∃c,Np_d I J t c b)
    (newfn : M.IsSetInjectionFromTo I Q B w) :
    ∃F',M.IsSetInjectionFromTo I F' B w∧∀a b,M.mem a T→(Rd_entry_d a b F'↔Rd_entry_d a b F) := by
  obtain ⟨l,li,lread⟩ := vp_digit_tag Z digits uw
  obtain ⟨h,hf,comp⟩ := ZF.fseq_compose_l I Z li.1 newfn.1
  have hinj : M.IsSetInjectionFromTo I h B w := ⟨hf,fun a b v av bv=>by
    obtain ⟨x,ax,xv⟩ := (comp.2 a v).mp av
    obtain ⟨y,by',yv⟩ := (comp.2 b v).mp bv
    exact newfn.2 a b x ax ((li.2 x y v xv yv).symm ▸ by')⟩
  let φ : BinarySchema 3 := ⟨closedₛ vpNameExtend_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  let ρ : Env M 3 := ⟨fun i=>[T,F,h].get i,fun _=>T⟩
  have sat a b : φ.denote ρ a b↔VpNameExtend (M:=M) T F h a b := by
    simp only [φ,schema_eval,vpNameExtend_sat_l Z]; rfl
  obtain ⟨F',f',fr⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source:=B) (target:=w)
    (fun a ab=>by
      by_cases at' : M.mem a T
      · obtain ⟨b,av⟩ := (fn.1.2.1 a).mp at'
        exact ⟨b,(sat a b).mpr (.inl ⟨at',av⟩)⟩
      · obtain ⟨b,av⟩ := (hf.2.1 a).mp ab
        exact ⟨b,(sat a b).mpr (.inr ⟨at',av⟩)⟩)
    (fun a _ b c ab ac=>by
      rcases (sat a b).mp ab with ⟨at',av⟩|⟨at',av⟩ <;> rcases (sat a c).mp ac with ⟨at'',av'⟩|⟨at'',av'⟩
      · exact fn.1.1.2 a b c av av'
      · exact (at'' at').elim
      · exact (at' at'').elim
      · exact hf.1.2 a b c av av')
    (fun a b _ ab=>((sat a b).mp ab).elim (fun h=>fn.1.output_mem_of_pairMember h.2) (fun v=>hf.output_mem_of_pairMember v.2))
  have rd a b : Rd_entry_d a b F'↔VpNameExtend (M:=M) T F h a b := by
    refine ((fr a b).trans (and_congr_right fun _=>sat a b)).trans ⟨And.right,fun h=>⟨?_,h⟩⟩
    exact h.elim (fun h=>sub a h.1) (fun h=>hf.input_mem_of_pairMember h.2)
  have no {a b c} (aC : Rd_entry_d a c F) (bC : Rd_entry_d b c h) : False := by
    obtain ⟨x,xt⟩ := oldtag a c aC
    obtain ⟨y,_,yc⟩ := (comp.2 b c).mp bC
    exact ne ((np_injective_l I digits xt ((lread y c).mp yc)).1)
  refine ⟨F',⟨f',?_⟩,?_⟩
  · intro a b c ac bc
    rcases (rd a c).mp ac with ⟨_,af⟩|⟨_,af⟩ <;> rcases (rd b c).mp bc with ⟨_,bf⟩|⟨_,bf⟩
    · exact fn.2 a b c af bf
    · exact (no af bf).elim
    · exact (no bf af).elim
    · exact hinj.2 a b c af bf
  · intro a b at'
    exact (rd a b).trans ⟨fun h=>h.elim And.right (fun h=>(h.1 at').elim),fun h=>.inl ⟨at',h⟩⟩

#print axioms vp_digit_tag
#print axioms vp_extend_injection
end UltimateL.RouteCol

