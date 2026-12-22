import UltimateL_WoodinGHBatchThread

/-! Two consecutive levels along the witness can be inspected in a
single finite assignment, regardless of the order of their time slots.
Extension in the recoded tree forces descent in the original quotients. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {ω P Q B e N κ I C F p l A a i y t n U : M.Domain}
  (wk : M.mem ω κ) (pair : M.IsCartesianProduct J Q ω P)
  (inj : M.IsSetInjectionFromTo J e Q B) (schedule : GhSchedule (M := M) ω N)
  (index : Fseq_space_d J ω ω I) (tab : Fn0_d I C F)
  (alpha : GhAlphabet Z ω P κ F p)
variable {x z m b c u H T J₀ D G : M.Domain}
  (hw : M.IsOmega ω) (ok : M.IsOrdinal κ)
  (space : Fseq_space_d J ω Q H) (tree : Tree_d H T)
  (prod : M.IsCartesianProduct J D ω B) (words : Fseq_space_d J ω D G)
  (join : GhJoinTree Z ω P Q T J₀ B e D G U)
  (xf : Fn0_d ω ω x) (yf : Fn0_d ω ω y) (guard : GhGuard (M := M) ω J₀ x y)
  (zf : Fn0_d ω p z) (ap : GhApprox Z ω P Q e N κ F p B D U x z)

include inj schedule tab hw ok space tree prod words join yf guard zf ap in
set_option maxHeartbeats 1200000 in
theorem gh_batch_drop {V W : M.Domain} (suc : M.SuccessorOf m n) (mw : M.mem m ω)
    (tf : Fn0_d n ω t) (ty : M.MemberSubset t y) (tv : Rd_entry_d t V F)
    (uf : Fn0_d m ω u) (uy : M.MemberSubset u y) (uw : Rd_entry_d u W F)
    (seen : GhSeen ω y N z n b) (seen' : GhSeen ω y N z m c)
    (active : GhActive (M := M) m P Q T u W) : GhLabelDrop n m P κ V W b c := by
  obtain ⟨i,iw,t',tf',ty',it,ib⟩ := seen
  obtain ⟨j,jw,u',uf',uy',ju,jc⟩ := seen'
  obtain rfl := ((ds_restrict_iff_l J (fn0_function_l K tf) (fn0_function_l K yf).1).mpr ty).eq Z.1
    ((ds_restrict_iff_l J (fn0_function_l K tf') (fn0_function_l K yf).1).mpr ty')
  obtain rfl := ((ds_restrict_iff_l J (fn0_function_l K uf) (fn0_function_l K yf).1).mpr uy).eq Z.1
    ((ds_restrict_iff_l J (fn0_function_l K uf') (fn0_function_l K yf).1).mpr uy')
  obtain ⟨k,kw,ik,jk⟩ := gh_later Z hw iw jw
  obtain ⟨l,lw,kl,ml⟩ := gh_later Z hw kw mw
  have ol := (hw.isOrdinal K).mem lw
  obtain ⟨s,A,R,X,a,d,sf,sx,h,good,enc,dz⟩ := ap l lw
  obtain ⟨f,pf,fb⟩ := gh_read_packed Z schedule tab zf enc dz (ol.transitive k kl i ik) it ib tf tv
  obtain ⟨g,pg,gc⟩ := gh_read_packed Z schedule tab zf enc dz (ol.transitive k kl j jk) ju jc uf uw
  obtain ⟨L,lW,hit⟩ := active
  refine ⟨f,g,L,fb,gc,lW,?_⟩
  intro v vl
  obtain ⟨vf,q,qt,qf,zip⟩ := hit v vl
  have nm := suc.predecessor_mem
  have nl := ol.transitive m ml n nm
  have nw := (hw.isOrdinal K).transitive m mw n nm
  have sub := ((hw.isOrdinal K).mem mw).transitive.memberSubset nm
  obtainₛ r,rc := ⟪v ↾ n⟫ using J
  obtainₛ q',qc := ⟪q ↾ n⟫ using J
  have rf := rc.isSetFunctionFromTo (fn0_function_l K vf) sub
  have fq := qc.isSetFunctionFromTo (fn0_function_l K qf) sub
  have qq := (ds_restrict_iff_l J fq (fn0_function_l K qf).1).mp qc
  have tu := gh_word_cut Z tf uf (fn0_function_l K yf).1 ty uy sub
  have tc := (ds_restrict_iff_l J (fn0_function_l K tf) (fn0_function_l K uf).1).mpr tu
  have z' := zip.restrict_l Z tc rc qc
  obtain ⟨v',fv,cv⟩ := ZF.fseq_compose_l J Z inj.1 (fn0_function_l K qf)
  obtain ⟨r',fr,cr⟩ := ZF.fseq_compose_l J Z inj.1 fq
  have rt := tree.2 q qt q' ((space q').mpr ⟨n,nw,fq⟩) qq
  obtainₛ sn,sc := ⟪s ↾ n⟫ using J
  obtainₛ sm,sd := ⟪s ↾ m⟫ using J
  have snf := sc.isSetFunctionFromTo (fn0_function_l K sf) (ol.transitive n nl)
  have smf := sd.isSetFunctionFromTo (fn0_function_l K sf) (ol.transitive m ml)
  have ra := gh_join_mem Z space tree inj prod words join guard h.1 sx nw nl (fn0_of_function_l K snf)
    ((ds_restrict_iff_l J snf (fn0_function_l K sf).1).mp sc) tf ty (fn0_of_function_l K rf)
    rt (fn0_of_function_l K fq) z' cr
  have va := gh_join_mem Z space tree inj prod words join guard h.1 sx mw ml (fn0_of_function_l K smf)
    ((ds_restrict_iff_l J smf (fn0_function_l K sf).1).mp sd) uf uy vf qt qf zip cv
  have cut := (ds_restrict_iff_l J fr fv.1).mpr (cr.mono_l J cv qq)
  obtain ⟨a₀,_,na⟩ := fv.2.2 n nm
  have edge := (gh_kb_read Z h.2.1).mpr ⟨va,ra,n,nw,fun j jn c =>
    ⟨fun e => (cut.2 j c).mpr ⟨jn,e⟩,fun e => ((cut.2 j c).mp e).2⟩,a₀,na,
    fun _ nb => (KP.mem_irrefl_d K n (fr.input_mem_of_pairMember nb)).elim⟩
  obtain ⟨a₁,ak,ar⟩ := good.1.2.1 r' ra
  obtain ⟨b₁,bk,bv⟩ := good.1.2.1 v' va
  obtain ⟨w,wa,lt⟩ := good.2.1 r' a₁ ar
  exact ⟨r,fn0_of_function_l K rf,(ds_restrict_iff_l J rf (fn0_function_l K vf).1).mp rc,
    a₁,ak,b₁,bk,(pf r (fn0_of_function_l K rf) a₁).mpr
      ((gh_packed_value Z (fn0_of_function_l K fq) z' cr).mpr (.inl ⟨ra,ar⟩)),
    (pg v vf b₁).mpr ((gh_packed_value Z qf zip cv).mpr (.inl ⟨va,bv⟩)),
    (ok.mem ak).transitive w wa b₁ (lt v' b₁ bv edge)⟩


include inj schedule index tab hw ok space tree prod words join yf guard zf ap in
theorem gh_batch_obstruction (dc : Dc_d J ω)
    (rows : ∀ s n V, M.mem n ω → Fn0_d n ω s → Rd_entry_d s V F →
      ∃ X, Rq_words_d n P X ∧ Maximal_d (ℳ := M) X V ∧ Cc_d ω X V)
    (hom : StrongPrefixHomogeneity Z ω P Q H T F)
    (pos : Tp_projection_d J ω ω Q H T y) : False := by
  obtain ⟨Y,h,hf,seen⟩ := gh_seen_labels Z schedule hw dc yf zf
  obtain ⟨M₀,mf,read⟩ := gh_normalized_prefix_tower Z hw index tab yf
  obtain ⟨coh,sec,joint⟩ := hom y yf pos M₀ read
  refine gh_complete_no_labels Z hw dc mf (fun n V nv => ?_) coh joint hf (κ := κ) ?_
  · obtain ⟨nw,s,sf,_,su⟩ := (read n V).mp nv
    obtain ⟨X,xs,u,_⟩ := rows s n V nw sf su
    exact ⟨X,xs,u.1⟩
  intro n m V W a b suc nv mw na mb
  obtain ⟨_,t,tf,ty,tv⟩ := (read n V).mp nv
  obtain ⟨l,u,uf,uy,uw⟩ := (read m W).mp mw
  obtain ⟨A,W',X,v,mw',aw,xs,vf,vy,hit⟩ := sec m l
  obtain rfl := (fn0_function_l K mf).1.2 m W W' mw mw'
  obtain rfl := ((ds_restrict_iff_l J (fn0_function_l K uf) (fn0_function_l K yf).1).mpr uy).eq Z.1
    ((ds_restrict_iff_l J (fn0_function_l K vf) (fn0_function_l K yf).1).mpr vy)
  refine gh_batch_drop Z inj schedule tab hw ok space tree prod words join yf guard zf ap
    suc l tf ty tv uf uy uw (seen n a na) (seen m b mb) ⟨A,aw,?_⟩
  intro r ra
  obtain ⟨rx,h⟩ := (hit r).mp ra
  exact ⟨(xs r).mp rx,h⟩

#print axioms gh_batch_drop
#print axioms gh_batch_obstruction
end UltimateL.Intro.RankMarker
