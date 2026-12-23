import UltimateL_WoodinGHReadyNativeRank
import YesMetaZFC.Model.SetTheory.Internal.OrdinalFoldSource
import YesMetaZFC.Model.SetTheory.Internal.SyntaxSource

/-! Upward absoluteness of all three ordinal coding operations used by
the original OD decoder. No KP or choice is assumed in the source. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {T : M.Domain} (tr : M.TransitiveSet T)
  (nt : Nonempty {x // M.mem x T}) (rud : Rd_closed_d T)
local_alias "N" => rt_model_l T nt
local_alias "P" => gh_rud_pair Z rud
local_alias "I" => rt_pair_l tr nt Z.1 P

theorem gh_rud_oc_pair_up (a b c : (N).Domain) (h : Oc_pair_d I a b c) :
    Oc_pair_d J a.val b.val c.val := by
  obtain ⟨t,p,code,at'⟩ := h
  exact ⟨t.val,p.val,(rt_kpair_l Z.1 (KP.exists_pair K) tr nt P p a b).mp code,
    rt_oc_at_up_l K tr nt P t p c at'⟩

theorem gh_rud_oc_read (F H d b a : (N).Domain) (dom : (N).IsDomainOf I d H) :
    Oc_read_d I F H b a ↔ Oc_read_d J F.val H.val b.val a.val := by
  have ent := rt_entry_l tr nt Z.1
  have domain := rt_domain_l Z.1 (KP.exists_pair K) tr nt P
  have ord := rt_ordinal_iff_l tr nt K
  constructor
  · rintro ⟨n,i,hn,hs,hi,hb,ha,ob,oa⟩
    exact ⟨n.val,i.val,(domain n H).mp hn,(rt_successor_l tr nt Z.1 n i).mp hs,
      (ord i).mp hi,(ent i b H).mp hb,(ent i a F).mp ha,(ord b).mp ob,(ord a).mp oa⟩
  rintro ⟨n,i,hn,hs,hi,hb,ha,ob,oa⟩
  have eq := hn.eq Z.1 ((domain d H).mp dom)
  subst n
  let i' : (N).Domain := ⟨i,tr d.val d.property i hs.predecessor_mem⟩
  exact ⟨d,i',dom,(rt_successor_l tr nt Z.1 d i').mpr hs,
    (ord i').mpr hi,(ent i' b H).mpr hb,(ent i' a F).mpr ha,(ord b).mpr ob,(ord a).mpr oa⟩

theorem gh_rud_oc_step_up (F H d c : (N).Domain) (dom : (N).IsDomainOf I d H)
    (step : Oc_step_d I F H c) : Oc_step_d J F.val H.val c.val := by
  rcases step with ⟨b,a,read,pair⟩|⟨miss,empty⟩
  · exact .inl ⟨b.val,a.val,(gh_rud_oc_read Z tr nt rud F H d b a dom).mp read,
      gh_rud_oc_pair_up Z tr nt rud b a c pair⟩
  refine .inr ⟨?_,fun t ht => empty ⟨t,tr c.val c.property t ht⟩ ht⟩
  rintro ⟨b,a,read⟩
  have save := read
  obtain ⟨_,_,_,_,_,hb,ha,_⟩ := read
  let b' : (N).Domain := ⟨b,(rd_entry_transitive_l tr H.property hb).2⟩
  let a' : (N).Domain := ⟨a,(rd_entry_transitive_l tr F.property ha).2⟩
  exact miss ⟨b',a',(gh_rud_oc_read Z tr nt rud F H d b' a' dom).mpr save⟩

theorem gh_rud_oc_fold_up (F n c : (N).Domain) (h : Oc_fold_d I F n c) :
    Oc_fold_d J F.val n.val c.val := by
  obtain ⟨H,hh,step⟩ := h
  refine ⟨H.val,⟨(rt_sequence_l K tr nt P H n).mp hh.1,?_⟩,
    gh_rud_oc_step_up Z tr nt rud F H n c hh.1.2.2 step⟩
  intro i hi y hiy
  have iy := rd_entry_transitive_l tr H.property hiy
  let i' : (N).Domain := ⟨i,iy.1⟩
  let y' : (N).Domain := ⟨y,iy.2⟩
  obtain ⟨L,cut,eq⟩ := hh.2 i' hi y' ((rt_entry_l tr nt Z.1 i' y' H).mpr hiy)
  have dom := cut.isDomainOf hh.1.2.2 (hh.1.1.transitive i' hi)
  exact ⟨L.val,(rt_restriction_l Z.1 (KP.exists_pair K) tr nt P L H i').mp cut,
    gh_rud_oc_step_up Z tr nt rud F L i' y' dom eq⟩

theorem gh_rud_oc_seq_up (w F c : (N).Domain) (h : Oc_seq_d I w F c) :
    Oc_seq_d J w.val F.val c.val := by
  obtain ⟨n,b,hn,hf,hb,hc⟩ := h
  exact ⟨n.val,b.val,hn,(rt_ordinal_sequence_l K tr nt P F n).mp hf,
    gh_rud_oc_fold_up Z tr nt rud F n b hb,gh_rud_oc_pair_up Z tr nt rud n b c hc⟩

theorem gh_rud_sc_node_up (c z : (N).Domain) (h : Sc_node_d I c z) :
    Sc_node_d J c.val z.val := by
  obtain ⟨k,p,i,j,t,hc,hp,ht,hz⟩ := h
  have code := rt_kpair_l Z.1 (KP.exists_pair K) tr nt P
  exact ⟨k.val,p.val,i.val,j.val,t.val,(code c k p).mp hc,(code p i j).mp hp,
    gh_rud_oc_pair_up Z tr nt rud _ _ _ ht,gh_rud_oc_pair_up Z tr nt rud _ _ _ hz⟩

theorem gh_rud_sc_rows_up (w n F G : (N).Domain) (hf : Sfm_d J w.val n.val F.val)
    (h : Sc_rows_d I w n F G) : Sc_rows_d J w.val n.val F.val G.val := by
  have ent := rt_entry_l tr nt Z.1
  have fn := (rt_function_from_l tr nt Z.1 (KP.exists_pair K) P G n w).mp h.1
  have forward r z (hrz : Rd_entry_d r z G.val) :
      M.mem r n.val ∧ ∃ c, Rd_entry_d r c F.val ∧ Sc_node_d J c z := by
    have rz := rd_entry_transitive_l tr G.property hrz
    let r' : (N).Domain := ⟨r,rz.1⟩
    let z' : (N).Domain := ⟨z,rz.2⟩
    obtain ⟨hr,c,hrc,hc⟩ := (h.2 r' z').mp ((ent r' z' G).mpr hrz)
    exact ⟨hr,c.val,(ent r' c F).mp hrc,gh_rud_sc_node_up Z tr nt rud c z' hc⟩
  refine ⟨fn,fun r z => ⟨forward r z,?_⟩⟩
  rintro ⟨hr,c,hrc,hc⟩
  obtain ⟨y,_,hy⟩ := fn.2.2 r hr
  obtain ⟨_,d,hrd,hd⟩ := forward r y hy
  have eq := hf.2.1.2.1.2 r c d hrc hrd
  subst d
  have eql := sc_node_unique_l J Z hc hd
  exact eql.symm ▸ hy

theorem gh_rud_sc_num_up (w a z : (N).Domain) (h : Sc_num_d I w a z) :
    Sc_num_d J w.val a.val z.val := by
  obtain ⟨n,F,k,G,c,hf,hg,hc,hz⟩ := h
  have hf' := (rt_sformula_l K tr nt P w a n F k).mp hf
  exact ⟨n.val,F.val,k.val,G.val,c.val,hf',
    gh_rud_sc_rows_up Z tr nt rud w n F G hf'.2.1 hg,
    gh_rud_oc_seq_up Z tr nt rud w G c hc,gh_rud_oc_pair_up Z tr nt rud _ _ _ hz⟩

#print axioms gh_rud_oc_pair_up
#print axioms gh_rud_oc_seq_up
#print axioms gh_rud_sc_num_up
end UltimateL.Intro.RankMarker
