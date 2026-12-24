import UltimateL_WoodinGHLarsonFairRun

/-! Decode all fulfilled jobs of the actual replay. The witnesses are
members of the single run y; no separate runs for the different jobs. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

structure GhLarsonFairWitnesses (w G L B τ x y : M.Domain) : Prop where
  nonempty : ∃ k, M.mem k w ∧ ∃ p, M.mem p G ∧ Rd_entry_d k p y
  nameAt : ∀ i a, Rd_entry_d i a x → ∃ k, M.mem k w ∧
    ∃ p, M.mem p G ∧ Rd_entry_d k p y ∧ GhLarsonNamePair τ p i a
  denseAt : ∀ i j D, Rd_entry_d i j y → Rd_entry_d j D B → ∃ k, M.mem k w ∧
    ∃ p, M.mem p G ∧ Rd_entry_d k p y ∧ M.mem p D
  directedAt : ∀ i j p q, Rd_entry_d i p y → Rd_entry_d j q y → M.mem p G → M.mem q G →
    ∃ k, M.mem k w ∧ ∃ r, M.mem r G ∧ Rd_entry_d k r y ∧ Rd_entry_d r p L ∧ Rd_entry_d r q L

include Z in
theorem gh_larson_later_than_two {w i j : M.Domain} (hw : M.IsOmega w)
    (iw : M.mem i w) (jw : M.mem j w) :
    ∃ b, M.mem b w ∧ ∀ k, M.mem k w → M.mem b k → M.mem i k ∧ M.mem j k := by
  have ow := hw.isOrdinal K
  rcases ow.compare_eq_l Z.1 iw jw with eq|ij|ji
  · exact ⟨j,jw,fun k _ jk => ⟨eq.symm ▸ jk,jk⟩⟩
  · exact ⟨j,jw,fun k kw jk => ⟨(ow.mem kw).transitive j jk i ij,jk⟩⟩
  · exact ⟨i,iw,fun k kw ik => ⟨ik,(ow.mem kw).transitive i ik j ji⟩⟩

set_option maxHeartbeats 1800000 in
include Z in
/-- The fixed global filter G reading x can be scheduled against the
fixed strategy sigma so that every restricted requirement is witnessed in
one compatible run. Only internal ordinal minima are used for choices. -/
theorem gh_larson_fair_witness_run {w κ D H O sigma P L B τ G x : M.Domain}
    (hw : M.IsOmega w) (ord : M.IsOrdinal κ) (dκ : M.MemberSubset D κ)
    (includeG : M.MemberSubset G D)
    (words : Fseq_space_d J w D H) (sig : M.IsSetFunctionFromTo J sigma H D)
    (own : ∀ i, M.mem i w → (M.mem i O ↔ Gm_even_d J w i))
    (rows : M.IsSetFunction J B) (xf : M.IsSetFunctionFromTo J x w w)
    (global : GhLarsonFilterOn P L B κ G) (value : GhLarsonValueOn w τ G x) :
    ∃ y, M.IsSetFunctionFromTo J y w D ∧ Gm_follows_d J true w sigma y ∧
      GhLarsonFairWitnesses w G L B τ x y := by
  have ow := hw.isOrdinal K
  obtain ⟨p₀,pG⟩ := global.2.2.1
  obtain ⟨N,S,np,sf,fair⟩ := gh_larson_fair_schedule Z hw
  obtain ⟨o,empty,oz⟩ := hw.1.1
  obtain ⟨e,eO,ez⟩ := hw.1.2 o oz
  obtain ⟨t,tE,tz⟩ := hw.1.2 e ez
  have oe : o ≠ e := fun q => empty o (q.symm ▸ eO.predecessor_mem)
  have ot : o ≠ t := fun q => empty o (q.symm ▸ (tE o).mpr (.inl eO.predecessor_mem))
  have et : e ≠ t := fun q => KP.mem_irrefl_d K e (q.symm ▸ tE.predecessor_mem)
  obtain ⟨U,uf,read⟩ := gh_larson_fair_move_table Z (N:=N) (o:=o) (e:=e) (t:=t)
    (L:=L) (B:=B) (τ:=τ) (x:=x) ord words dκ includeG pG sig sf
  obtain ⟨y,yf,run⟩ := gh_larson_run_of_move_table Z hw words uf
  have step {i h p} (iw : M.mem i w) (hy : M.IsRestrictionOf J h y i) (ip : Rd_entry_d i p y) :
      (M.mem i O ∧ Rd_entry_d h p sigma) ∨ (¬ M.mem i O ∧ ∃ c, M.mem c w ∧ Rd_entry_d i c S ∧
        GhLarsonJobResponse Z N o e t G L B τ x h c p p₀) := by
    have hF := hy.isSetFunctionFromTo yf (ow.transitive.memberSubset iw)
    obtain ⟨m,_,hm,move⟩ := ((read h p).mp (run i iw h hy p ip)).2
    have eq := hm.domain_eq_l Z.1 (fn0_of_function_l K hF)
    exact eq ▸ move
  have follows : Gm_follows_d J true w sigma y := by
    intro i iw it h hy p ip
    have io := (own i iw).mpr (show Gm_even_d J w i from it)
    exact (step iw hy ip).elim And.right (fun b => (b.1 io).elim)
  have serve {c b : M.Domain} (cw : M.mem c w) (bw : M.mem b w)
      (ready : ∀ k, M.mem k w → M.mem b k → ∀ h, M.IsRestrictionOf J h y k →
        ∃ p, GhLarsonJobWitness Z N o e t G L B τ x h c p) :
      ∃ k p h, M.mem k w ∧ M.mem b k ∧ Rd_entry_d k p y ∧
        M.IsRestrictionOf J h y k ∧ GhLarsonJobWitness Z N o e t G L B τ x h c p := by
    obtain ⟨k,kw,bk,odd,kc⟩ := fair c b cw bw
    obtain ⟨h,_,hy,_⟩ := ds_prefix_l J Z hw yf kw
    obtain ⟨p,_,kp⟩ := yf.2.2 k kw
    rcases step kw hy kp with ⟨yes,_⟩|⟨_,c',_,kc',answer⟩
    · exact (odd ((own k kw).mp yes)).elim
    have eq := sf.1.2 k c' c kc' kc
    have reply : GhLarsonJobResponse Z N o e t G L B τ x h c p p₀ := eq ▸ answer
    rcases reply with ⟨jp,_⟩|⟨_,no⟩
    · exact ⟨k,p,h,kw,bk,kp,hy,jp⟩
    · obtain ⟨q,jq⟩ := ready k kw bk h hy
      exact (no q jq.1 jq).elim
  have nameAt i a (ia : Rd_entry_d i a x) : ∃ k, M.mem k w ∧
      ∃ p, M.mem p G ∧ Rd_entry_d k p y ∧ GhLarsonNamePair τ p i a := by
    obtain ⟨iw,p,pg,pa⟩ := (value i a).mp ia
    obtain ⟨c,cw,code⟩ := np_total_l J np oz iw
    obtain ⟨k,q,h,kw,_,kq,_,jq⟩ := serve cw iw (fun _ _ _ _ _ =>
      ⟨p,pg,.inl ⟨i,a,code,ia,pa⟩⟩)
    refine ⟨k,kw,q,jq.1,kq,?_⟩
    rcases jq.2 with ⟨i',a',code',ia',qa'⟩|⟨i',j,R,code',_⟩|⟨l,i',j,u,v,code',_⟩
    · have ii := (np_injective_l J np code code').2
      have ia'' : Rd_entry_d i a' x := ii.symm ▸ ia'
      have qa'' : GhLarsonNamePair τ q i a' := ii.symm ▸ qa'
      exact xf.1.2 i a' a ia'' ia ▸ qa''
    · exact (oe (np_injective_l J np code code').1).elim
    · exact (ot (np_injective_l J np code code').1).elim
  have denseAt i j R (ij : Rd_entry_d i j y) (jr : Rd_entry_d j R B) :
      ∃ k, M.mem k w ∧ ∃ p, M.mem p G ∧ Rd_entry_d k p y ∧ M.mem p R := by
    have iw := yf.input_mem_of_pairMember ij
    have jk := dκ j (yf.output_mem_of_pairMember ij)
    obtain ⟨r,rg,rR⟩ := global.2.2.2.2.2 j jk R jr
    obtain ⟨c,cw,code⟩ := np_total_l J np ez iw
    obtain ⟨k,p,h,kw,_,kp,hy,jp⟩ := serve cw iw (fun _ _ ik _ hz =>
      ⟨r,rg,.inr (.inl ⟨i,j,R,code,(hz.2 i j).mpr ⟨ik,ij⟩,jr,rR⟩)⟩)
    refine ⟨k,kw,p,jp.1,kp,?_⟩
    rcases jp.2 with ⟨i',a,code',_⟩|⟨i',j',R',code',ij',jr',pr'⟩|⟨l,i',k',a,b,code',_⟩
    · exact (oe (np_injective_l J np code' code).1).elim
    · have ii := (np_injective_l J np code code').2
      have hread : Rd_entry_d i j' h := ii.symm ▸ ij'
      have yread := ((hy.2 i j').mp hread).2
      have jj := yf.1.2 i j' j yread ij
      have jr'' : Rd_entry_d j R' B := jj ▸ jr'
      exact rows.2 j R' R jr'' jr ▸ pr'
    · exact (et (np_injective_l J np code code').1).elim
  have directedAt i j p q (ip : Rd_entry_d i p y) (jq : Rd_entry_d j q y)
      (pg : M.mem p G) (qg : M.mem q G) :
      ∃ k, M.mem k w ∧ ∃ r, M.mem r G ∧ Rd_entry_d k r y ∧ Rd_entry_d r p L ∧ Rd_entry_d r q L := by
    have iw := yf.input_mem_of_pairMember ip
    have jw := yf.input_mem_of_pairMember jq
    obtain ⟨b,bw,late⟩ := gh_larson_later_than_two Z hw iw jw
    obtain ⟨l,lw,code₂⟩ := np_total_l J np iw jw
    obtain ⟨c,cw,code⟩ := np_total_l J np tz lw
    obtain ⟨r,rg,rp,rq⟩ := global.2.2.2.2.1 p pg q qg
    obtain ⟨k,u,h,kw,_,ku,hy,ju⟩ := serve cw bw (fun k kw bk _ hz => by
      obtain ⟨ik,jk⟩ := late k kw bk
      exact ⟨r,rg,.inr (.inr ⟨l,i,j,p,q,code,code₂,
        (hz.2 i p).mpr ⟨ik,ip⟩,(hz.2 j q).mpr ⟨jk,jq⟩,pg,qg,rp,rq⟩)⟩)
    refine ⟨k,kw,u,ju.1,ku,?_⟩
    rcases ju.2 with ⟨i',a,code',_⟩|⟨i',j',R,code',_⟩|⟨l',i',j',a,b',code',code₂',ia,jb,_,_,ua,ub⟩
    · exact (ot (np_injective_l J np code' code).1).elim
    · exact (et (np_injective_l J np code' code).1).elim
    · have eq := (np_injective_l J np code code').2
      obtain ⟨ii,jj⟩ := np_injective_l J np (eq ▸ code₂) code₂'
      have ia' : Rd_entry_d i a h := ii.symm ▸ ia
      have jb' : Rd_entry_d j b' h := jj.symm ▸ jb
      have ap := yf.1.2 i a p ((hy.2 i a).mp ia').2 ip
      have bq := yf.1.2 j b' q ((hy.2 j b').mp jb').2 jq
      exact ⟨ap ▸ ua,bq ▸ ub⟩
  obtain ⟨a,_,oa⟩ := xf.2.2 o oz
  obtain ⟨k,kw,p,pg,kp,_⟩ := nameAt o a oa
  exact ⟨y,yf,follows,⟨⟨k,kw,p,pg,kp⟩,nameAt,denseAt,directedAt⟩⟩

#print axioms gh_larson_fair_witness_run
end UltimateL.Intro.RankMarker
