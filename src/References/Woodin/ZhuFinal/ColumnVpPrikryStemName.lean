import ColumnVpPrikryGenericHOD
import ColumnPrikryGenericHit
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.HODSeat.UBScaleSource YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate PrikryStemName / prikryStemName_m (P b τ) in M using Z.1 :=
  ⟪∀q,q∈τ↔∃p∈P,∃t C a s,kpair0_sat_l(p,t,C)∧a∈t∧Check_d(b,a,s)∧kpair0_sat_l(q,s,p)⟫

include Z in
theorem prikry_stem_name {w F X U P b O : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d J w X F)
    (pc : ∀ p,M.mem p P↔MathiasCondition Z w F X U p)
    (bp : M.mem b P) (op : Ob_d O P) (ob : Ob_d O b) :
    ∃τ,Name_d M P τ∧PrikryStemName (M:=M) P b τ∧Ob_d O τ := by
  obtain ⟨A,prod⟩ := ZF.exists_cartesianProduct Z J w X
  obtain ⟨S,sr,sname⟩ := check_image_l Z bp A
  let φ : BinarySchema 1 := ⟨closedₛ .existsE (.existsE (.existsE
    (.conj (kpair0_m (.bound 3) (.bound 2) (.bound 1))
      (.conj (.mem .newest (.bound 2)) (check_m (.bound 5) .newest (.bound 4))))))⟩
  let ρ : Env M 1 := ⟨fun _=>b,fun _=>b⟩
  have read s p : φ.denote ρ s p↔∃t C a,KPair_d M p t C∧M.mem a t∧Check_d M b a s := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,kpair0_sat_l Z.1,
      Formula.satisfies_mem_iff,check_sat_l M Z.1]
    rfl
  obtain ⟨τ,nt,tr,_⟩ := name_comp_l M Z φ ρ P S sname
  have law : PrikryStemName (M:=M) P b τ := by
    intro q
    rw [tr q]
    constructor
    · rintro ⟨s,p,ss,pp,qs,hit⟩
      obtain ⟨t,C,a,pt,at',ck⟩ := (read s p).mp hit
      exact ⟨p,pp,t,C,a,s,pt,at',ck,qs⟩
    · rintro ⟨p,pp,t,C,a,s,pt,at',ck,qs⟩
      obtain ⟨t',C',pt',ct⟩ := (pc p).mp pp
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pt pt'
      obtain ⟨n,nw,tf⟩ := (space t).mp ct.1
      obtain ⟨i,x,ix⟩ := tf.1.1 a at'
      have ent : Rd_entry_d i x t := ⟨a,ix,at'⟩
      have aa := (prod a).mpr ⟨i,(hw.isOrdinal K).transitive n nw i (tf.input_mem_of_pairMember ent),x,tf.output_mem_of_pairMember ent,ix⟩
      exact ⟨s,p,(sr s).mpr ⟨a,aa,ck⟩,pp,qs,(read s p).mpr ⟨t,C,a,pt,at',ck⟩⟩
  refine ⟨τ,nt,law,?_⟩
  let ψ : UnarySchema 2 := ⟨closedₛ prikryStemName_m (.bound 1) (.bound 2) .newest⟩
  let η : Env M 2 := ⟨fun i=>[P,b].get i,fun _=>O⟩
  apply ob_closed_l Z O ψ η (Fin.cases op (Fin.cases ob (fun i=>i.elim0)))
  intro V
  have rr : ψ.denote η V↔PrikryStemName (M:=M) P b V := by
    simp only [ψ,schema_eval,prikryStemName_sat_l Z]
    rfl
  exact rr.trans ⟨fun h=>Z.1.eq_of_same_members _ _ (fun q=>(h q).trans (law q).symm),fun eq=>eq.symm ▸ law⟩

#print axioms prikry_stem_name
end UltimateL.RouteCol
