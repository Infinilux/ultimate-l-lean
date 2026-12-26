import ColumnLCFDLocalTarget

namespace UltimateL.RouteLCFD
open YesMetaZFC.SetTheory Definitional.Project Internal InnerModel LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (AC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l AC
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1800000

/-- T-sign preservation is a property of the actual singleton support
measures, not of a postulated embedding. The slice A is the actual set
of κ-sequences whose unique coordinate lies in T. -/
def TupleTSigns (w κ L F T : M.Domain) : Prop :=
  ∀ n o a α D U A, M.mem n w → (∀ z, ¬M.mem z o) → M.SuccessorOf n o →
    M.mem α L → Fn0_d n L a → Rd_entry_d o α a →
    Ep_space_d κ n D → Rd_entry_d a U F →
    (∀ s, M.mem s A ↔ M.mem s D ∧ ∃ β, M.mem β T ∧ Rd_entry_d o β s) →
    (M.mem A U ↔ M.mem α T)

set_predicate LcfdCoordSign_d / lcfdCoordSign_m (o T D s) in M :=
  ⟪s ∈ D ∧ ∃ β ∈ T, rd_entry0_sat_l(o, β, s)⟫

/-- Native coordinate seeds collapse to the literal ordinal α; a same-
support constant T computes its actual membership by atomic Łoś. -/
theorem tuple_ultra_sign_read {w κ L F X R Q N S b d j T T' : M.Domain}
    (ex : Ex_short_d I w κ L F) (source : Ep_source_d I w κ Q X R)
    (hm : Smem_d I b X R) (hn : Smem_d I d N S)
    (ultra : It_ultra_d I w κ L F b d j)
    (hT : M.mem T X) (hTT : Rd_entry_d T T' j)
    (sign : TupleTSigns w κ L F T) :
    ∀ α, M.mem α L → (M.mem α T' ↔ M.mem α T) := by
  obtain ⟨X₀,R₀,N₀,S₀,J,O,G,A,p,V,W₀,q,c,C,W,i,e,mx,nx,system,limit,_,wc,bij,_,_,constants,_,comp⟩:=ultra
  obtain ⟨ex₀,er⟩:=smdl_unique_l I mx.1 hm.1
  obtain ⟨en,es⟩:=smdl_unique_l I nx.1 hn.1
  subst X₀ R₀ N₀ S₀
  have family := ex.measures.source_l K (fun _ D _ _=>ZF.exists_powerSet Z D) X
  have seed := (ep_seed_collapse_l Z source ex.critical.1.transitive ex.length.transitive family
    (ex.coherent.source_l I X) ex.atoms (ex.normal.source_l X) system limit wc
    (fn0_of_function_l K bij.1.1)).2
  intro α hα
  obtain ⟨n,⟨o,ho,succ⟩,hnw⟩:=source.omega.exists_ordinalOne_mem
  obtain ⟨a,fa,ar⟩:=ZF.exists_constantFunction Z I (source:=n) hα
  have ha := fn0_of_function_l K fa
  have single x (hx : M.mem x n) : x = o := ((succ x).mp hx).elim (fun h=>(ho x h).elim)
    (Z.1.eq_of_same_members x o)
  have haJ := (system.indices a).mpr ⟨n,hnw,ha,fun x y z hx hy=>
    (single x (fa.input_mem_of_pairMember hx)).trans (single y (fa.input_mem_of_pairMember hy)).symm⟩
  have oa := (ar o α).mpr ⟨succ.predecessor_mem,rfl⟩
  obtain ⟨D,hDX,space⟩:=source.space_l Z hnw
  obtain ⟨f,hf,coord⟩:=source.coordinate_l Z hnw space succ.predecessor_mem
  have ff := coord.1.mono_target_l (source.transitive κ source.cardinal_mem)
  obtain ⟨E,_,fv⟩:=ep_repr_exists_l Z family system limit haJ ha space hf ff
  have ea := seed α E ⟨n,a,o,D,f,ha,oa,space,coord,fv⟩
  obtain ⟨g,_,gf,gc,H,gv,ht⟩:=ep_value_constant_l Z source family system limit constants comp hnw haJ ha space hT hTT
  obtain ⟨U,haU⟩:=family.total n a hnw ha
  have ultra := family.at_l Z.1 haU ha space
  let ρ : Env M 3 := ⟨Fin.cases D (Fin.cases T (fun _=>o)),fun _=>o⟩
  let φ : UnarySchema 3 := {code:=closedₛ lcfdCoordSign_m (.bound 3) (.bound 2) (.bound 1) .newest}
  have hoX := source.transitive w source.omega_mem o (source.omega.transitive K n hnw o succ.predecessor_mem)
  obtain ⟨B,hBX,br⟩:=sc_separate_source_l I Z source.omega source.transitive hm source.theory φ
    (by
      simp only [schema_read,φ]
      exact .conj (.mem ..) (.existsMem _ (rd_entry0_delta_l ..))) ρ
    (Fin.cases hDX (Fin.cases hT (fun _=>hoX))) hDX
  have read s : M.mem s B ↔ M.mem s D ∧ ∃ β, M.mem β T ∧ Rd_entry_d o β s := by
    have h : φ.denote ρ s ↔ M.mem s D ∧ ∃ β, M.mem β T ∧ Rd_entry_d o β s := readₛ lcfdCoordSign_sat_l Z.1 ..
    rw [br s,h]
    exact ⟨And.right,fun h=>⟨h.1,h⟩⟩
  have los := (ep_repr_atoms_l Z family system limit haU fv gv).2
  have atomic : Rp_rel_d I X U R f g ↔ M.mem B U := by
    constructor
    · rintro ⟨P,hPU,hP⟩
      apply ultra.upward P B hPU hBX
      · exact fun s hs=>((read s).mp hs).1
      · intro s hs
        have sd := ultra.base.bounds P hPU s hs
        obtain ⟨x,hx,y,hy,hsx,hsy,rel⟩:=hP s hs
        have eq := (fn0_function_l K gf).1.2 s y T hsy (gc s sd)
        exact (read s).mpr ⟨sd,x,eq ▸ (hm.2 x y |>.mp rel).2.2,((coord.2 s x).mp hsx).2⟩
    · intro hBU
      refine ⟨B,hBU,fun s hs=>?_⟩
      obtain ⟨sd,y,hy,oy⟩:=(read s).mp hs
      have hyX := source.transitive T hT y hy
      exact ⟨y,hyX,T,hT,(coord.2 s y).mpr ⟨sd,oy⟩,gc s sd,(hm.2 y T).mpr ⟨hyX,hT,hy⟩⟩
  exact (wc.member_l (fn0_of_function_l K bij.1.1) bij.1.2 ea ht).symm.trans
    (los.trans (atomic.trans (sign n o a α D U B hnw ho succ hα ha oa space haU read)))

#print axioms tuple_ultra_sign_read
end UltimateL.RouteLCFD
