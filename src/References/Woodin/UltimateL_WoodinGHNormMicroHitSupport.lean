import UltimateL_WoodinGHNormMicroPairSupport
import UltimateL_WoodinGHNormStageTagSupport

/-! Full witness support for a positive OD read at a successor level.
A root tape is retained in one actual finite microstep, including every
row of a possibly nonstandard finite syntax table. Negative conditions
are preserved for intermediate subcarriers only, not unrestrictedly
above the selected successor. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1400000
variable {w V U A P Q : M.Domain} (hw : M.IsOmega w) (tower : GhNormMicroTower Z w V U A P Q)
def GhMicroCarries (M : Structure.{0}) (Q : M.Domain) (p : M.Domain → Prop) : Prop :=
  GhMicroAt M Q (fun L=>∀ T, M.MemberSubset L T → p T)
include Z hw tower in
private theorem m_and {p q : M.Domain → Prop} (left : GhMicroCarries M Q p) (right : GhMicroCarries M Q q) :
    GhMicroCarries M Q (fun T=>p T ∧ q T) := by
  obtain ⟨i,L,edge,⟨A,al,pa⟩,B,bl,pb⟩ := gh_norm_micro_at_join Z hw tower left right
  exact ⟨i,L,edge,fun T lt=>⟨pa T (fun x xa=>lt x (al x xa)),pb T (fun x xb=>lt x (bl x xb))⟩⟩
include Z hw tower in
private theorem m_finite (l : List M.Domain) (all : ∀ x∈l, M.mem x U) :
    GhMicroCarries M Q (fun T=>∀ x∈l, M.mem x T) := by
  obtain ⟨i,L,edge,sub⟩ := gh_norm_micro_at_finite Z hw tower l all
  exact ⟨i,L,edge,fun _ lt x hx=>lt x (sub x hx)⟩
include Z hw tower in
private theorem m_pair {a b c : M.Domain} (h : GhPairCert J U a b c) :
    GhMicroCarries M Q (fun T=>GhPairCert J T a b c) := by
  obtain ⟨i,L,edge,yes⟩ := gh_norm_micro_pair_at Z hw tower h
  exact ⟨i,L,edge,fun _ lt=>gh_pair_cert_up Z lt yes⟩
include Z hw tower in
private theorem m_rows {n H : M.Domain} (nw : M.mem n w) (fn : M.IsSetFunction J H) :
    GhMicroCarries M Q (fun T=>∀ i, M.mem i n → ∀ c, Rd_entry_d i c H → GhPairBelow J U T c) := by
  obtain ⟨i,L,edge,yes⟩ := gh_norm_micro_pair_table Z hw tower nw fn
  exact ⟨i,L,edge,fun _ lt k kn c kc=>gh_pair_below_up Z lt (yes k kn c kc)⟩
include Z hw tower in
private theorem m_sequence {F c : M.Domain} (h : GhSeqTape Z U w F c) :
    GhMicroCarries M Q (fun T => GhSeqTape Z T w F c) := by
  obtain ⟨n,b,H,hu,nw,hf,hh,rows,final,hc⟩ := h
  have last : GhMicroCarries M Q (fun T => GhPairBelow J U T b) := by
    obtain ⟨i,L,edge,q⟩ := gh_norm_micro_pair_below Z hw tower b
    exact ⟨i,L,edge,fun _ lt => gh_pair_below_up Z lt q⟩
  obtain ⟨i,L,edge,keep⟩ := m_and Z hw tower
    (m_finite Z hw tower [H] (by simp [hu])) (m_and Z hw tower
      (m_rows Z hw tower nw hh.2.1) (m_and Z hw tower last (m_pair Z hw tower hc)))
  refine ⟨i,L,edge,fun T lt => ?_⟩
  obtain ⟨ht,save,bt,ct⟩ := keep T lt
  refine ⟨n,b,H,ht H (by simp),nw,hf,hh,?_,gh_step_tape_down Z final bt,ct⟩
  intro j jn y jy
  obtain ⟨G,cut,step⟩ := rows j jn y jy
  exact ⟨G,cut,gh_step_tape_down Z step (save j jn y jy)⟩

include Z hw tower in
private theorem m_syntax {a z : M.Domain} (h : GhSyntaxTape Z U w a z) :
    GhMicroCarries M Q (fun T => GhSyntaxTape Z T w a z) := by
  obtain ⟨n,F,k,G,c,nu,fu,gu,hf,hg,rows,hc,hz⟩ := h
  obtain ⟨i,L,edge,keep⟩ := m_and Z hw tower
    (m_finite Z hw tower [n,F,G] (by simp [nu,fu,gu])) (m_and Z hw tower
      (m_rows Z hw tower hf.2.1.1 hg.1.1) (m_and Z hw tower
        (m_sequence Z hw tower hc) (m_pair Z hw tower hz)))
  refine ⟨i,L,edge,fun T lt => ?_⟩
  obtain ⟨objs,save,ct,zt⟩ := keep T lt
  simp only [List.forall_mem_cons] at objs
  refine ⟨n,F,k,G,c,objs.1,objs.2.1,objs.2.2.1,hf,hg,?_,ct,zt⟩
  intro r y ry
  obtain ⟨d,rd,node⟩ := rows r y ry
  exact ⟨d,rd,gh_node_tape_down Z node (save r (hg.1.input_mem_of_pairMember ry) y ry)⟩

include Z hw tower in
private theorem m_local {X e a s x : M.Domain} (h : GhLocalTape Z U w X e a s x) :
    GhMicroCarries M Q (fun T => M.MemberSubset T U → GhLocalTape Z T w X e a s x) := by
  obtain ⟨E,es,⟨c,R,n,f,g,m,F,k,H,Y,ct,rt,nt,ft,gt,mt,Ft,kt,Ht,Yt,rest⟩,uniq⟩ := h
  obtain ⟨b,L,edge,keep⟩ := m_finite Z hw tower [E,c,R,n,f,g,m,F,k,H,Y] (by
    simp only [List.forall_mem_cons]
    exact ⟨es.1,ct,rt,nt,ft,gt,mt,Ft,kt,Ht,Yt,by simp⟩)
  refine ⟨b,L,edge,fun T lt tu => ?_⟩
  have objs := keep T lt
  simp only [List.forall_mem_cons] at objs
  obtain ⟨et,c',r',n',f',g',m',F',k',H',Y',_⟩ := objs
  exact ⟨E,gh_assignments_restrict Z tu et es,
    ⟨c,R,n,f,g,m,F,k,H,Y,c',r',n',f',g',m',F',k',H',Y',rest⟩,
    fun y yt pos => uniq y (tu y yt) (gh_fixed_local_mono Z tu pos)⟩

include Z hw tower in
private theorem m_rank {α X : M.Domain} (h : Vr_d U α X) :
    GhMicroCarries M Q (fun T => M.MemberSubset T U → Vr_d T α X) := by
  obtain ⟨B,F,bu,fu,cert⟩ := h
  obtain ⟨b,L,edge,keep⟩ := m_finite Z hw tower [B,F] (by simp [bu,fu])
  exact ⟨b,L,edge,fun T lt tu =>
    ⟨B,F,keep T lt B (by simp),keep T lt F (by simp),fun t ht => cert t (tu t ht)⟩⟩

include Z hw tower in
private theorem m_root {q x : M.Domain} (h : GhRootTape Z U w q x) :
    GhMicroCarries M Q (fun T => M.MemberSubset T U → GhRootTape Z T w q x) := by
  obtain ⟨α,z,p,t,X,e,a,s,wu,xu,Xu,eu,au,su,pair,pair',rank,he,ex,sc,os,loc⟩ := h
  have objs := m_finite Z hw tower [w,x,X,e,a,s] (by simp [wu,xu,Xu,eu,au,su])
  obtain ⟨b,L,edge,keep⟩ := m_and Z hw tower objs <|
    m_and Z hw tower (m_pair Z hw tower pair) <|
    m_and Z hw tower (m_pair Z hw tower pair') <|
    m_and Z hw tower (m_rank Z hw tower rank) <|
    m_and Z hw tower (m_syntax Z hw tower sc) <|
    m_and Z hw tower (m_sequence Z hw tower os) (m_local Z hw tower loc)
  refine ⟨b,L,edge,fun T lt tu => ?_⟩
  obtain ⟨mem,a1,a2,a3,a4,a5,a6⟩ := keep T lt
  simp only [List.forall_mem_cons] at mem
  obtain ⟨wt,xt,Xt,et,at',st,_⟩ := mem
  exact ⟨α,z,p,t,X,e,a,s,wt,xt,Xt,et,at',st,a1,a2,a3 tu,he,ex,a4,a5,a6 tu⟩


include Z hw tower in
theorem gh_norm_micro_hit_support {q x : M.Domain} (tr : M.TransitiveSet U) (rud : Rd_closed_d U)
    (wu : M.mem w U) (hit : GhFixedHit (M:=M) U q x) :
    ∃ i L, Rd_entry_d i L Q ∧ M.mem w L ∧ M.mem q L ∧ M.mem x L ∧
      ∀ T, M.MemberSubset L T → M.MemberSubset T U → GhRootTape Z T w q x := by
  obtain ⟨i,L,edge,keep⟩ := m_root Z hw tower ((gh_root_tape_read Z tr rud hw wu).mp hit)
  have lu := tr L (tower.inside i L edge).1
  obtain ⟨_,_,_,_,_,_,_,_,wl,xl,_,_,_,_,_,pair,_⟩ := keep L (fun _=>id) lu
  exact ⟨i,L,edge,wl,pair.2.2.1,xl,keep⟩

#print axioms gh_norm_micro_hit_support
end UltimateL.Intro.RankMarker
