import ColumnZhuEvaluatedCertLetters
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro
variable {M:Structure.{0}}(CM:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 4500000

theorem zhu_evaluated_node_push {w η C₀ A j C C' F F' T T' ec:M.Domain}{Φ:List Lr_formula}
    {S:ZhuFiniteAdequateCapture CM w η C₀ A Φ}(map:ZhuEvaluatedMap CM S j)
    (hw:M.IsOmega w)(cc:Rd_entry_d C C' j)(tt:Rd_entry_d T T' j)
    (fs:Fseq_space_d I w C F)(_fs':Fseq_space_d I w C' F')
    (tree:Tree_d F T)(ef:M.IsSetFunctionFromTo I ec C C')
    (letters:∀u v,Rd_entry_d u v ec→Rd_entry_d u v j)
    {s s':M.Domain}(st:M.mem s T)(_sf':M.mem s' F')(rec:Fseq_recode_d I ec s s'):
    M.mem s' T':=by
  have sW:=S.W0tr T (map.inj.1.input_mem_of_pairMember tt) s st
  obtain ⟨u,uU,su⟩:=map.inj.1.2.2 s sW
  obtain ⟨n,nw,sf⟩:=(fs s).mp (tree.1 s st)
  have nn:=zhu_evaluated_map_natural CM map hw nw
  have uf:=fn0_function_l K ((zhu_evaluated_map_fn CM map hw su nn cc).mp (fn0_of_function_l K sf))
  have s'f:=rec.function_l I Z ef sf
  have rle i b (ib:Rd_entry_d i b s'):Rd_entry_d i b u:=by
    have iw: M.mem i w:=(hw.isOrdinal K).transitive n nw i (s'f.input_mem_of_pairMember ib)
    obtain ⟨a,ia,ab⟩:=(rec.2 i b).mp ib
    exact (zhu_evaluated_map_entry CM map hw su (zhu_evaluated_map_natural CM map hw iw) (letters a b ab)).mp ia
  have eq:s'=u:=by
    apply Z.1.eq_of_same_members
    intro p
    constructor
    · intro ps
      obtain ⟨i,b,hp⟩:=s'f.1.1 p ps
      obtain ⟨q,hq,qu⟩:=rle i b ⟨p,hp,ps⟩
      exact I.unique hq hp▸qu
    · intro pu
      obtain ⟨i,b,hp⟩:=uf.1.1 p pu
      have ib:Rd_entry_d i b u:=⟨p,hp,pu⟩
      obtain ⟨b',b'C,ib'⟩:=s'f.2.2 i (uf.input_mem_of_pairMember ib)
      have eq:b'=b:=uf.1.2 i b' b (rle i b' ib') ib
      obtain ⟨q,hq,qs⟩:=eq▸ib'
      exact I.unique hq hp▸qs
  exact eq.symm▸(zhu_evaluated_map_mem CM map su tt).mp st

/-- The ordinal map of the actual true collapse evaluation gives an
actual old-tree embedding with all three real tracks fixed. No
external tree-embedding or bounded branch-range premise remains. -/
theorem zhu_evaluated_cert_embedding {w η C₀ A j Λ P Q C cr cd F T Λ' P' Q' C' cr' cd' F' T':M.Domain}
    {Φ:List Lr_formula}{S:ZhuFiniteAdequateCapture CM w η C₀ A Φ}
    (map:ZhuEvaluatedMap CM S j)(hw:M.IsOmega w)
    (old:ZhuGlobalCertFrame Z w Λ P Q C cr cd)
    (new:ZhuGlobalCertFrame Z w Λ' P' Q' C' cr' cd')
    (ll:Rd_entry_d Λ Λ' j)(pp:Rd_entry_d P P' j)(qq:Rd_entry_d Q Q' j)(cc:Rd_entry_d C C' j)
    (tt:Rd_entry_d T T' j)
    (fs:Fseq_space_d I w C F)(fs':Fseq_space_d I w C' F')(tree:Tree_d F T):
    ∃ f ep eq ec,ZhuCertLift Z w Λ P Q C Λ' P' Q' C' f ep eq ec∧
      (∀r s,M.mem r T→M.mem s F'→Fseq_recode_d I ec r s→M.mem s T'):=by
  obtain ⟨f,fi,fr⟩:=zhu_evaluated_map_restrict CM map ll
  obtain ⟨ep,eq,ec,lift⟩:=zhu_cert_lift_exists Z old new fi
  have letters u v (uv:Rd_entry_d u v ec):Rd_entry_d u v j:=
    zhu_evaluated_cert_letters CM map hw old lift pp qq cc (fun a b ab=>((fr a b).mp ab).2) uv
  exact ⟨f,ep,eq,ec,lift,fun r s rt sf rec=>zhu_evaluated_node_push CM map hw cc tt fs fs' tree lift.c.inj.1 letters rt sf rec⟩

#print axioms zhu_evaluated_node_push
#print axioms zhu_evaluated_cert_embedding
end UltimateL.RouteCol
