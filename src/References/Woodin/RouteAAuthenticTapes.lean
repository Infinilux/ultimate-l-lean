import RouteAAuthenticCode
/- Source restriction of cff81c52 project declarations, all original bodies. -/
namespace UltimateL.RouteAOriginal.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
section
variable {T : M.Domain} (tr : M.TransitiveSet T)
  (nt : Nonempty {x // M.mem x T}) (rud : Rd_closed_d T)
local_alias "N" => rt_model_l T nt
local_alias "P" => gh_rud_pair Z rud
local_alias "I" => rt_pair_l tr nt Z.1 P

theorem gh_pair_cert_read (a b c : (N).Domain) :
    Oc_pair_d I a b c ↔ GhPairCert J T a.val b.val c.val := by
  have cp := rt_kpair_l Z.1 (KP.exists_pair K) tr nt P
  have ord := rt_ordinal_iff_l tr nt K
  have order := rt_oc_order_l Z.1 (KP.exists_pair K) tr nt P
  have pred := rt_predecessor_l Z.1 (KP.exists_pair K) tr nt P
  have collapse := rt_order_collapse_l Z.1 (KP.exists_pair K) tr nt P
  have range := rt_range_l tr nt Z.1 (KP.exists_pair K) P
  constructor
  · rintro ⟨t,p,pair,ot,X,R,o,px,D,F,pr,cf,ran⟩
    exact ⟨a.property,b.property,c.property,t.val,t.property,p.val,p.property,X.val,X.property,
      R.val,R.property,D.val,D.property,F.val,F.property,(cp p a b).mp pair,(ord t).mp ot,
      (order R X t).mp o,px,(pred D R X p).mp pr,(collapse F R X D).mp cf,(range c F).mp ran⟩
  rintro ⟨_,_,_,t,tt,p,pt,X,xt,R,rt,D,dt,F,ft,pair,ot,o,px,pr,cf,ran⟩
  let t' : (N).Domain := ⟨t,tt⟩
  let p' : (N).Domain := ⟨p,pt⟩
  let X' : (N).Domain := ⟨X,xt⟩
  let R' : (N).Domain := ⟨R,rt⟩
  let D' : (N).Domain := ⟨D,dt⟩
  let F' : (N).Domain := ⟨F,ft⟩
  exact ⟨t',p',(cp p' a b).mpr pair,(ord t').mpr ot,X',R',(order R' X' t').mpr o,px,D',F',
    (pred D' R' X' p').mpr pr,(collapse F' R' X' D').mpr cf,(range c F').mpr ran⟩
end
variable {T : M.Domain}
section
variable (tr : M.TransitiveSet T) (nt : Nonempty {x // M.mem x T}) (rud : Rd_closed_d T)
local_alias "N" => rt_model_l T nt
local_alias "P" => gh_rud_pair Z rud
local_alias "I" => rt_pair_l tr nt Z.1 P

theorem gh_step_tape_read (F H d c : (N).Domain) (dom : (N).IsDomainOf I d H) :
    Oc_step_d I F H c ↔ GhStepTape Z T F.val H.val c.val := by
  have read := gh_rud_oc_read Z tr nt rud F H d
  constructor
  · intro h
    rcases h with ⟨b,a,r,p⟩|miss
    · exact .inl ⟨b.val,a.val,(read b a dom).mp r,(gh_pair_cert_read Z tr nt rud b a c).mp p⟩
    rcases gh_rud_oc_step_up Z tr nt rud F H d c dom (.inr miss) with ⟨b,a,r,_⟩|no
    · have keep := r
      obtain ⟨_,_,_,_,_,hb,ha,_⟩ := r
      let b' : (N).Domain := ⟨b,(rd_entry_transitive_l tr H.property hb).2⟩
      let a' : (N).Domain := ⟨a,(rd_entry_transitive_l tr F.property ha).2⟩
      exact (miss.1 ⟨b',a',(read b' a' dom).mpr keep⟩).elim
    exact .inr no
  rintro (⟨b,a,r,p⟩|⟨no,zero⟩)
  · let b' : (N).Domain := ⟨b,p.1⟩
    let a' : (N).Domain := ⟨a,p.2.1⟩
    exact .inl ⟨b',a',(read b' a' dom).mpr r,(gh_pair_cert_read Z tr nt rud b' a' c).mpr p⟩
  exact .inr ⟨fun ⟨b,a,r⟩ => no ⟨b.val,a.val,(read b a dom).mp r⟩,fun x => zero x.val⟩

theorem gh_restriction_stays {H i L : M.Domain} (ht : M.mem H T) (it : M.mem i T)
    (r : M.IsRestrictionOf J L H i) (closure : Rd_closed_d T) : M.mem L T := by
  obtain ⟨B,bt,ran⟩ := closure.exists_l K .range ht ht ht
  obtain ⟨G,gt,gr⟩ := gh_rud_restriction Z closure ht it bt
  have eq : G = L := Z.1.eq_of_same_members G L (fun p => by
    constructor
    · intro pg
      obtain ⟨a,ha,b,_,hp⟩ := gr.2.1 p pg
      obtain ⟨q,hq,ql⟩ := (r.2 a b).mpr ⟨ha,p,hp,gr.1 p pg⟩
      exact (J).unique hp hq ▸ ql
    intro pl
    obtain ⟨a,b,hp⟩ := r.1 p pl
    obtain ⟨ha,he⟩ := (r.2 a b).mp ⟨p,hp,pl⟩
    obtain ⟨q,hq,qg⟩ := (gr.2.2 a ha b ((ran b).mpr ⟨a,he⟩)).mpr he
    exact (J).unique hp hq ▸ qg)
  exact eq ▸ gt

set_option maxHeartbeats 1300000 in
theorem gh_seq_tape_read (w F c : (N).Domain) :
    Oc_seq_d I w F c ↔ GhSeqTape Z T w.val F.val c.val := by
  have en := rt_entry_l tr nt Z.1
  have rr := rt_restriction_l Z.1 (KP.exists_pair K) tr nt P
  have step := gh_step_tape_read Z tr nt rud F
  have seq := rt_sequence_l K tr nt P
  have os := rt_ordinal_sequence_l K tr nt P
  constructor
  · rintro ⟨n,b,nw,hf,⟨H,hh,final⟩,hc⟩
    refine ⟨n.val,b.val,H.val,H.property,nw,(os F n).mp hf,(seq H n).mp hh.1,?_,
      (step H n b hh.1.2.2).mp final,(gh_pair_cert_read Z tr nt rud n b c).mp hc⟩
    intro i hi y iy
    have own := rd_entry_transitive_l tr H.property iy
    let a : (N).Domain := ⟨i,own.1⟩
    let v : (N).Domain := ⟨y,own.2⟩
    obtain ⟨L,r,s⟩ := hh.2 a hi v ((en a v H).mpr iy)
    have dom := r.isDomainOf hh.1.2.2 (hh.1.1.transitive a hi)
    exact ⟨L.val,(rr L H a).mp r,(step L a v dom).mp s⟩
  rintro ⟨n,b,H,ht,nw,hf,hh,rows,final,hc⟩
  let n' : (N).Domain := ⟨n,hc.1⟩
  let b' : (N).Domain := ⟨b,hc.2.1⟩
  let H' : (N).Domain := ⟨H,ht⟩
  have hh' := (seq H' n').mpr hh
  refine ⟨n',b',nw,(os F n').mpr hf,⟨H',⟨hh',?_⟩,(step H' n' b' hh'.2.2).mpr final⟩,
    (gh_pair_cert_read Z tr nt rud n' b' c).mpr hc⟩
  intro i hi y iy
  obtain ⟨L,r,s⟩ := rows i.val hi y.val ((en i y H').mp iy)
  let l : (N).Domain := ⟨L,gh_restriction_stays Z ht i.property r rud⟩
  have cut := (rr l H' i).mpr r
  exact ⟨l,cut,(step l i y (cut.isDomainOf hh'.2.2 (hh'.1.transitive i hi))).mpr s⟩
end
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

end UltimateL.RouteAOriginal.RankMarker
