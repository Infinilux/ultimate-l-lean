import UltimateL_WoodinGHReadyFoldTape

/-! Internal syntax, including all nonstandard formula rows. For each
row of the actual table both nested ordinal pairings are retained. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {T U S κ : M.Domain}

def GhNodeTape (T c z : M.Domain) : Prop :=
  ∃ k p i j t, KPair_d M c k p ∧ KPair_d M p i j ∧
    GhPairCert J T i j t ∧ GhPairCert J T k t z

def GhSyntaxTape (T w a z : M.Domain) : Prop :=
  ∃ n F k G c, M.mem n T ∧ M.mem F T ∧ M.mem G T ∧ Sformula_d J w a n F k ∧
    Sc_rows_d J w n F G ∧ (∀ r y, Rd_entry_d r y G → ∃ d, Rd_entry_d r d F ∧ GhNodeTape Z T d y) ∧
    GhSeqTape Z T w G c ∧ GhPairCert J T c k z

theorem gh_node_tape_down {c z : M.Domain}
    (h : GhNodeTape Z U c z) (save : GhPairBelow J U T z) : GhNodeTape Z T c z := by
  obtain ⟨k,p,i,j,t,hc,hp,ht,hz⟩ := h
  exact ⟨k,p,i,j,t,hc,hp,(save k t hz).2 i j ht,(save k t hz).1⟩

section
variable (tr : M.TransitiveSet T) (nt : Nonempty {x // M.mem x T}) (rud : Rd_closed_d T)
local_alias "N" => rt_model_l T nt
local_alias "P" => gh_rud_pair Z rud
local_alias "I" => rt_pair_l tr nt Z.1 P

theorem gh_node_tape_read (c z : (N).Domain) :
    Sc_node_d I c z ↔ GhNodeTape Z T c.val z.val := by
  have code := rt_kpair_l Z.1 (KP.exists_pair K) tr nt P
  have save := gh_pair_cert_read Z tr nt rud
  constructor
  · rintro ⟨k,p,i,j,t,hc,hp,ht,hz⟩
    exact ⟨k.val,p.val,i.val,j.val,t.val,(code c k p).mp hc,(code p i j).mp hp,
      (save i j t).mp ht,(save k t z).mp hz⟩
  rintro ⟨k,p,i,j,t,hc,hp,ht,hz⟩
  let k' : (N).Domain := ⟨k,hz.1⟩
  let i' : (N).Domain := ⟨i,ht.1⟩
  let j' : (N).Domain := ⟨j,ht.2.1⟩
  let t' : (N).Domain := ⟨t,hz.2.1⟩
  obtain ⟨p',tag⟩ := (I).total i' j'
  have eq := (J).unique hp ((code p' i' j').mp tag)
  subst p
  exact ⟨k',p',i',j',t',(code c k' p').mpr hc,tag,(save i' j' t').mpr ht,(save k' t' z).mpr hz⟩

set_option maxHeartbeats 1300000 in
theorem gh_syntax_tape_read (w a z : (N).Domain) :
    Sc_num_d I w a z ↔ GhSyntaxTape Z T w.val a.val z.val := by
  have en := rt_entry_l tr nt Z.1
  have form := rt_sformula_l K tr nt P
  have save := gh_pair_cert_read Z tr nt rud
  have seq := gh_seq_tape_read Z tr nt rud
  have node := gh_node_tape_read Z tr nt rud
  constructor
  · rintro ⟨n,F,k,G,c,hf,hg,hc,hz⟩
    have hf' := (form w a n F k).mp hf
    refine ⟨n.val,F.val,k.val,G.val,c.val,n.property,F.property,G.property,hf',
      gh_rud_sc_rows_up Z tr nt rud w n F G hf'.2.1 hg,?_,
      (seq w G c).mp hc,(save c k z).mp hz⟩
    intro r y ry
    have own := rd_entry_transitive_l tr G.property ry
    let r' : (N).Domain := ⟨r,own.1⟩
    let y' : (N).Domain := ⟨y,own.2⟩
    obtain ⟨_,d,rd,h⟩ := (hg.2 r' y').mp ((en r' y' G).mpr ry)
    exact ⟨d.val,(en r' d F).mp rd,(node d y').mp h⟩
  rintro ⟨n,F,k,G,c,nT,ft,gt,hf,hg,rows,hc,hz⟩
  let n' : (N).Domain := ⟨n,nT⟩
  let F' : (N).Domain := ⟨F,ft⟩
  let k' : (N).Domain := ⟨k,hz.2.1⟩
  let G' : (N).Domain := ⟨G,gt⟩
  let c' : (N).Domain := ⟨c,hz.1⟩
  refine ⟨n',F',k',G',c',(form w a n' F' k').mpr hf,
    ⟨(rt_function_from_l tr nt Z.1 (KP.exists_pair K) P G' n' w).mpr hg.1,?_⟩,
    (seq w G' c').mpr hc,(save c' k' z).mpr hz⟩
  intro r y
  constructor
  · intro h
    have ry := (en r y G').mp h
    obtain ⟨d,rd,st⟩ := rows r.val y.val ry
    let d' : (N).Domain := ⟨d,(rd_entry_transitive_l tr ft rd).2⟩
    exact ⟨hg.1.input_mem_of_pairMember ry,d',(en r d' F').mpr rd,(node d' y).mpr st⟩
  · rintro ⟨rn,d,rd,st⟩
    exact (en r y G').mpr ((hg.2 r.val y.val).mpr ⟨rn,d.val,(en r d F').mp rd,
      gh_rud_sc_node_up Z tr nt rud d y st⟩)
end

#print axioms gh_syntax_tape_read
end UltimateL.Intro.RankMarker
