import ColumnLCFDFixedSyntax

namespace UltimateL.RouteLCFD
open YesMetaZFC.SetTheory Definitional.Project Internal InnerModel LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 2500000

/-- Recover elementarity for the actual restricted *binary relation*, not
only membership. The large map carries the exact native finite truth
table. Bounded Tarski recursion checks its image without any externally
wellfounded syntax or countability of the carrier. -/
theorem lcfd_diagram_restrict {w η X R N S b d J V Y U U' c e r : M.Domain}
    (hw:M.IsOmega w) (rx:V_d I η X) (lim:M.IsLimitOrdinal η) (wX:M.mem w X)
    (nt:M.TransitiveSet N) (hm:Smem_d I b X R) (hn:Smem_d I d N S) (hj:Smap_d I w b d X N J)
    (vy:Rd_entry_d V Y J) (uu:Rd_entry_d U U' J)
    (cM:Smdl_d I c V U) (eM:Smdl_d I e Y U')
    (cut:M.IsRestrictionOf I r J V) (rf:M.IsSetInjectionFromTo I r V Y) :
    Smap_d I w c e V Y r := by
  have xt:=v_transitive_l I rx
  have vX:=hj.1.1.input_mem_of_pairMember vy
  obtain ⟨P,prod⟩:=ZF.exists_cartesianProduct Z I w w
  obtain ⟨O,ops⟩:=ZF.exists_cartesianProduct Z I w P
  obtain ⟨L,ls⟩:=ZF.fseq_space_exists_l I Z hw O
  obtain ⟨C,codes⟩:=scode_exists_l I Z hw
  obtain ⟨wfix,ofix,cfix,lfix,_⟩:=lcfd_fixed_syntax Z hw rx lim wX nt hm hn hj prod ops ls codes
  have oX:=hj.1.1.input_mem_of_pairMember ofix
  obtain ⟨A,sp⟩:=ZF.fseq_space_exists_l I Z hw V
  have aX:=ZF.v_fseq_mem_l I Z rx lim hw wX vX sp
  obtain ⟨T,tbound,tr⟩:=sft_table_l Z w V U C A
  obtain ⟨B,hB,cB,aB⟩:=v_joint_bound_l I rx (hj.1.1.input_mem_of_pairMember cfix) aX
  have tX:=v_relation_mem_l I rx lim hB (fun p hp=>by
    obtain ⟨a,ha,s,hs,pair⟩:=tbound p hp
    exact ⟨a,cB a ha,s,aB s hs,pair⟩)
  obtain ⟨A',_,aa⟩:=hj.1.1.2.2 A aX
  obtain ⟨T',_,tt⟩:=hj.1.1.2.2 T tX
  have sp' : Fseq_space_d I w Y A' := by
    have h := smap_delta_l I Z hw xt nt hm hn hj (n:=3)
      (sft_fseq_m (.bound 2) (.bound 1) .newest) (by simp -implicitDefEqProofs)
      (sft_fseq_delta_l ..) ⟨Fin.cases A (Fin.cases V (fun _=>w)),fun _=>A⟩
      ⟨Fin.cases A' (Fin.cases Y (fun _=>w)),fun _=>A'⟩ (Fin.cases aa (Fin.cases vy (fun _=>wfix)))
    have left : Formula.satisfies (⟨Fin.cases A (Fin.cases V (fun _=>w)),fun _=>A⟩ : Env M 3)
      (sft_fseq_m (.bound 2) (.bound 1) .newest) := (sft_fseq_sat_l Z.1 ..).mpr ((sft_fseq_iff_l Z hw).mpr sp)
    exact (sft_fseq_iff_l Z hw).mp ((sft_fseq_sat_l Z.1 ..).mp (h.mp left))
  apply (smap_finite_iff_l Z hw cM eM).mpr
  refine ⟨rf,?_⟩
  intro i n F E D iw prog bnd hE hD k kn f g fe gd assn
  have ff := fn0_of_function_l K ((hE f).mp fe)
  have gg := fn0_of_function_l K ((hD g).mp gd)
  have Ffn : M.IsSetFunctionFromTo I F n O := ⟨prog.2.1.2.1,prog.2.1.2.2,fun i hi=>by
    obtain ⟨v,iv⟩:=(prog.2.1.2.2 i).mp hi
    exact ⟨v,sfm_node_mem_l I Z hw prod ops (hw.transitive K n prog.1 i hi) (prog.2.2 i v iv),iv⟩⟩
  have ffix:=lfix F ((ls F).mpr ⟨n,prog.1,Ffn⟩)
  have nf:=hj.natural_l Z hw xt nt hm hn wX
  have p:=fb_program_of_l K prog iw bnd (fn0_of_function_l K Ffn)
  have chart := sft_chart_l Z hw p codes sp tr
  let ρ : Env M 9 := ⟨Fin.cases T (Fin.cases C (Fin.cases A (Fin.cases U (Fin.cases V (Fin.cases F (Fin.cases O (Fin.cases n (fun _=>i)))))))),fun _=>T⟩
  let σ : Env M 9 := ⟨Fin.cases T' (Fin.cases C (Fin.cases A' (Fin.cases U' (Fin.cases Y (Fin.cases F (Fin.cases O (Fin.cases n (fun _=>i)))))))),fun _=>T'⟩
  have mapρ : ∀h,Rd_entry_d (ρ.bound h) (σ.bound h) J :=
    Fin.cases tt (Fin.cases cfix (Fin.cases aa (Fin.cases uu (Fin.cases vy (Fin.cases ffix
      (Fin.cases ofix (Fin.cases (nf n prog.1) (fun _=>nf i iw))))))))
  let φ : Formula 1 9 := sft_chart_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4)
    (.bound 3) (.bound 2) (.bound 1) (.bound 0)
  have rh := smap_delta_l I Z hw xt nt hm hn hj φ (by simp -implicitDefEqProofs [φ]) (sft_chart_delta_l ..) ρ σ mapρ
  have chart' : Sft_chart_d K i n O F Y U' A' C T' := (sft_chart_sat_l K ..).mp
    (rh.mp ((sft_chart_sat_l K ..).mpr chart))
  have fp := (sp f).mpr ⟨i,iw,(hE f).mp fe⟩
  obtain ⟨g',_,fg'⟩:=hj.1.1.2.2 f (xt A aX f fp)
  have gn := (hj.function_l Z hw xt nt hm hn (nf i iw) vy fg').mp ff
  have eq := gn.ext_l Z.1 gg (fun l hl=>by
    obtain ⟨x,hx,lx⟩:=ff.2.1 l hl
    obtain ⟨y,_,xy⟩:=rf.1.2.2 x hx
    exact ⟨y,(hj.entry_l Z hw xt nt hm hn (nf l (hw.transitive K i iw l hl))
      ((cut.2 x y).mp xy).2 fg').mp lx,assn l hl x y lx xy⟩)
  subst g'
  have transfer := smap_delta_l I Z hw xt nt hm hn hj (n:=5)
    (sft_at_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)
    (by simp -implicitDefEqProofs) (sft_at_delta_l ..)
    ⟨Fin.cases f (Fin.cases k (Fin.cases F (Fin.cases T (fun _=>C)))),fun _=>f⟩
    ⟨Fin.cases g (Fin.cases k (Fin.cases F (Fin.cases T' (fun _=>C)))),fun _=>g⟩
    (Fin.cases fg' (Fin.cases (nf k (hw.transitive K n prog.1 k kn)) (Fin.cases ffix (Fin.cases tt (fun _=>cfix)))))
  have value : Sft_at_d C T F k f ↔ Sft_at_d C T' F k g :=
    (sft_at_sat_l Z.1 ..).symm.trans (transfer.trans (sft_at_sat_l Z.1 ..))
  exact (sft_chart_truth_l Z hw p codes sp chart hE kn fe).symm.trans
    (value.trans (sft_chart_truth_l Z hw p codes sp' chart' hD kn gd))

#print axioms lcfd_diagram_restrict
end UltimateL.RouteLCFD
