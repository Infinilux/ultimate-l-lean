import UBOrdinalTable
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include Z in
theorem ordinal_finite_table {k : Nat} (rows : Fin k → M.Domain)
    (ord : ∀ i a, M.mem a (rows i) → M.IsOrdinal a) :
    ∃ C H n bnd, (∀ c, M.mem c C → M.IsOrdinal c) ∧ Num_d k n ∧ M.IsOrdinal n ∧
      M.IsOrdinal bnd ∧ Wt_seq_d I rows H ∧ M.IsSetFunction I H ∧ M.IsDomainOf I n H ∧
      (∀ i A, Rd_entry_d i A H → M.MemberSubset A bnd) ∧ OrdinalTable Z H C := by
  obtain ⟨S,ss⟩ := wt_set_l K rows
  obtain ⟨bnd,obnd,bd⟩ := KPi.ordinal_bound_l (ZF.models_kpi_l Z) S
  obtain ⟨n,nn⟩ := num_exists_l K k
  obtain ⟨H,hh⟩ := wt_seq_exists_l I K rows
  obtain ⟨w,hw⟩ := ZF.exists_omega Z
  have hn := (hw.isOrdinal K).mem (num_mem_l Z.1 hw nn)
  have fn := hh.function_l I K nn (fun i=>(ss _).mpr ⟨i,rfl⟩)
  have row i A (iA : Rd_entry_d i A H) : M.MemberSubset A bnd := by
    obtain ⟨j,ji,rfl⟩ := (hh.entries i A).mp iA
    exact fun a aa=>bd _ ((ss _).mpr ⟨j,rfl⟩) a aa (ord j a aa)
  obtain ⟨C,ordC,law⟩ := ordinal_table_exists Z hn obnd fn.1 fn.2.1 row
  exact ⟨C,H,n,bnd,ordC,nn,hn,obnd,hh,fn.1,fn.2.1,row,law⟩

variable {N : Structure.{v}} (W : N.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP W)

include Z W in
theorem ordinal_finite_table_decode (e : FullMap N M) (inner : Im_d e.map) {k : Nat}
    {rows : Fin k → M.Domain} {C : N.Domain} {H n bnd : M.Domain}
    (nn : Num_d k n) (on : M.IsOrdinal n) (ob : M.IsOrdinal bnd)
    (hh : Wt_seq_d I rows H) (hf : M.IsSetFunction I H)
    (hd : M.IsDomainOf I n H) (row : ∀ i A, Rd_entry_d i A H → M.MemberSubset A bnd)
    (law : OrdinalTable Z H (e.map C)) :
    ∃ (H₀ n₀ : N.Domain) (rows₀ : Fin k → N.Domain), Num_d k n₀ ∧ M.IsDomainOf I n (e.map H₀) ∧
      N.IsSetFunction J H₀ ∧ N.IsDomainOf J n₀ H₀ ∧ Wt_seq_d J rows₀ H₀ ∧
      OrdinalTable W H₀ C ∧ e.map H₀=H ∧ (∀ i, e.map (rows₀ i)=rows i) := by
  obtain ⟨n₀,en⟩ := inner.ord n on
  obtain ⟨b₀,eb⟩ := inner.ord bnd ob
  have on₀ := (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mpr (en.symm ▸ on)
  have ob₀ := (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mpr (eb.symm ▸ ob)
  have nn₀ : Num_d k n₀ := by
    obtain ⟨j,hj⟩ := num_exists_l (ZF.modelsKP W) k
    have nj : Num_d k (e.map j) := image_num_l e.map e.inj e.full W.1 Z.1 hj
    have eq := e.inj ((num_unique_l Z.1 nj nn).trans en.symm)
    exact eq ▸ hj
  obtain ⟨H₀,eq,hf₀,hd₀,row₀,law₀⟩ := ordinal_table_decode Z W e on₀ ob₀ hf (en.symm ▸ hd)
    (fun i A ia=>eb.symm ▸ row i A ia) law
  have existsRows (i : Fin k) : ∃ v : N.Domain, e.map v=rows i ∧ ∀ j, Num_d i.val j → Rd_entry_d j v H₀ := by
    obtain ⟨j,nj⟩ := num_exists_l K i.val
    have edge := (hh.entries j (rows i)).mpr ⟨i,nj,rfl⟩
    obtain ⟨j',v,edge',ej,ev⟩ := image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full (eq.symm ▸ edge)
    refine ⟨v,ev,fun j₀ nj₀=>?_⟩
    have eqj := e.inj ((num_unique_l Z.1 (image_num_l e.map e.inj e.full W.1 Z.1 nj₀) nj).trans ej.symm)
    exact eqj.symm ▸ edge'
  obtain ⟨rows₀,hr⟩ := wt_collect_l existsRows
  -- Every standard slot is now known; reconstruct Wt_seq_d.
  have seq : Wt_seq_d J rows₀ H₀ := by
    refine ⟨hf₀.1,fun i x=>⟨?_,?_⟩⟩
    · intro ix
      obtain ⟨j,hj⟩ := (wt_num_members_l W.1 nn₀ i).mp ((hd₀ i).mpr ⟨x,ix⟩)
      exact ⟨j,hj,hf₀.2 i (rows₀ j) x ((hr j).2 i hj) ix⟩
    · rintro ⟨j,hj,rfl⟩
      exact (hr j).2 i hj
  exact ⟨H₀,n₀,rows₀,nn₀,eq.symm ▸ hd,hf₀,hd₀,seq,law₀,eq,fun i=>(hr i).1⟩

#print axioms ordinal_finite_table
#print axioms ordinal_finite_table_decode
end UltimateL.HODSeat.UBScaleSource
