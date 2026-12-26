import UltimateL_WoodinGHNormIntrinsicPacket
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

attribute [local irreducible] ghNormExternalEval

/-- The elementary interpreter is obtained *from* the first-order raw chart
conditions; knowing the actual answer graph is not among those conditions. -/
theorem gh_norm_raw_interprets {w R f g T L G : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (raw : GhNormChartBase (M:=M) w R f g T L G) :
    GhNormCertificateDiagram Z w R f g T L G := by
  obtain ⟨sub,tr,Q,wc,read,edge,anc⟩ := raw
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  let hne : ∃ x, M.mem x R := ⟨f,fr⟩
  obtain ⟨v,vt,_⟩ := wc.function.2.1 f fr
  let tn : Nonempty {x // M.mem x T} := ⟨⟨v,vt⟩⟩
  obtain ⟨j,jedge,_,jt⟩ := collapse_formula Z hne wc (gh_forward_congr Z wc edge) tn
  refine ⟨sub,wc.onto,fun a v ar => anc a ar v,?_⟩
  intro n m φ cl bounded p q t v ρ hf hg vr vg
  let O := smdl_structure_l J (R:=Q) hne
  let η : Env O n := ⟨fun i => ⟨v (t i),vr i⟩,fun _ => ⟨f,fr⟩⟩
  exact (gh_real_raw_truth Z real idx sub read hne φ cl p q t v hf hg η (fun _=>rfl)).trans
    ((jt φ η).trans ((rt_model_delta_l tr tn bounded (image_env_l j η)).trans
      (Formula.closed_env_l φ cl (funext fun i =>
        (fn0_function_l K wc.function).1.2 _ _ _ (jedge (η.bound i)) (vg i)))))

private theorem cert_val (R x f g H c : M.Domain) (q : Rt_form_m 4) :
    GhNormCertValue R x f g q H c ↔ Rt_truth_d H R q (fun i => [c,x,f,g].get i) :=
  Iff.of_eq (congrArg (Rt_truth_d H R q) (funext (Fin.cases rfl (fun _=>rfl))))

/-- Pointwise read for every row of an accepted actual diagram, including
rows other than the one initially used to find it. -/
theorem gh_norm_actual_packet_reads {w R f g H L G T D t x r z c : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (hr : M.MemberSubset H R) (xr : M.mem x R)
    (raw : GhNormChartBase (M:=M) w R f g T L G)
    (tags : GhNormChartTags (M:=M) w R f g H L G D t)
    (rr : M.mem r R) (zr : M.mem z R) (pair : GhCodePair w f g r z c) :
    GhNormCertValue R x f g (ghNormExternalEval ghNormActualWindowRead) H c ↔
      St_d D ghNormODRealRead_m (fun i => [z,r,t].get i) := by
  obtain ⟨nb,nbr,nD,nDr,m,_,md,nbt,nDD,rd,tag⟩ := tags
  have chart := gh_norm_raw_interprets Z real idx raw
  have rf a (ar : M.mem a R) := fn0_of_function_l K ((real.2 a).mp ar)
  obtain ⟨az,azp⟩ := gh_codePair_exists Z real.1 idx (rf z zr) idx.fst
  obtain ⟨ar,arp⟩ := gh_codePair_exists Z real.1 idx (rf r rr) idx.fst
  have edge u v : (∃ c, M.mem c H ∧ GhCodePair w f g u v c) ↔
      Rt_truth_d H R gh_real_edge_t (fun i => [u,v,f,g].get i) := by
    rw [gh_real_edge_truth Z real idx.fst hr]
    exact exists_congr fun _ => and_comm
  have read := gh_norm_external_eval_on_pair Z real idx ghNormActualWindowRead
    (fun u ur => (rd u ur).trans (edge u f)) (fun u ur => (show u=m ↔ ∀ i, M.mem i u ↔ M.mem i m from ⟨fun h => h ▸ fun _ => Iff.rfl,Z.1.eq_of_same_members u m⟩).trans ((tag u ur).trans (edge u g)))
    xr rr zr nbr nDr pair azp arp md
  let v : Fin 6 → M.Domain := fun i => [az,ar,nb,nD,f,g].get i
  let η : Env M 4 := ⟨fun i => [z,r,t,D].get i,fun _ => D⟩
  have names : ∀ i : Fin 4, Rd_entry_d (v i.castSucc.castSucc) (η.bound i) G :=
    Fin.cases (chart.anchors z az zr azp) (Fin.cases (chart.anchors r ar rr arp)
      (Fin.cases nbt (Fin.cases nDD (fun j => j.elim0))))
  have dom : ∀ i : Fin 4, M.mem (v i.castSucc.castSucc) R :=
    Fin.cases ((real.2 az).mpr (fn0_function_l K azp.1))
      (Fin.cases ((real.2 ar).mpr (fn0_function_l K arp.1))
        (Fin.cases nbr (Fin.cases nDr (fun j=>j.elim0))))
  exact (cert_val R x f g H c _).trans (read.trans
    (gh_norm_diagram_chi_exact Z chart ghNormODRealRead_m gh_norm_od_real_read_closed 4 5
      (fun i=>i.castSucc.castSucc) v rfl rfl dom names))

/-- A legal intrinsic raw packet is built inside the hard branch.
The row minimum is taken in the ambient N, not in its real-named shell. -/
theorem gh_norm_hard_actual_raw {w R I x f g E A S U β ζ θ B Y : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (words : Fseq_space_d J w w I)
    (xr : M.mem x R) (th : Theta J R θ) (zero : GhNormThetaZero Z R θ)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ)
    (br : M.MemberSubset B R) (source : Seed (M:=M) B R Y) (gen : ∀ y, La_d Y y) :
    ∃ H γ t, GhNormActualRaw Z (ghNormExternalEval ghNormActualWindowRead) w R I x f g H B γ t := by
  obtain ⟨P,S₀,FS,cone,seed,all,rs,fn,onto⟩ := gh_norm_actual_generator_seed Z real words br source gen
  obtain ⟨r,t,rr,ort,pay⟩ := gh_norm_hard_fixed_od_real Z real idx xr th zero hard
  have pay' z (zr : M.mem z R) := (pay z zr).trans
    (Formula.closed_env_l (η:=⟨fun i => [z,r,t].get i,fun _ => S₀⟩)
      ghNormODRealRead_m gh_norm_od_real_read_closed rfl)
  obtain ⟨T,N,γ,D,F,W,A₀,b,tr,sT,inc,fn',onto',γT,dT,fT,wT,aT,bT,bD,og,ob,cert,entry,ge,ja,reads⟩ :=
    gh_norm_real_named_reflection Z real idx all seed.transitive rs fn onto rr ort
      ghNormODRealRead_m gh_norm_od_real_read_closed pay'
  have rt : M.MemberSubset R T := fun z zr => inc z (seed.transitive R rs z zr)
  obtain ⟨G,gf,go,anchor⟩ := gh_marked_surjection Z real idx rt fn' onto'
  obtain ⟨L,Q,lr,_,qr,edge,wc⟩ := gh_forward_code Z real idx tr gf go
  have raw : GhNormChartBase (M:=M) w R f g T L G := ⟨lr,tr,Q,wc,qr,edge,fun a ar v => anchor a v ar⟩
  obtain ⟨nb,nbr,nbe⟩ := go b bT
  obtain ⟨nD,nDr,nDe⟩ := go D dT
  have rf a (ar : M.mem a R) := fn0_of_function_l K ((real.2 a).mp ar)
  obtain ⟨m,mp⟩ := gh_codePair_exists Z real.1 idx (rf nb nbr) (rf nD nDr)
  have mr := (real.2 m).mpr (fn0_function_l K mp.1)
  obtain ⟨H,hs,data,mk⟩ := gh_norm_pack_oracle_lanes Z real idx lr mr
  have lane u v : Rt_truth_d H R gh_real_edge_t (fun i => [u,v,f,g].get i) ↔
      ∃ c, M.mem c H ∧ GhCodePair w f g u v c := by
    rw [gh_real_edge_truth Z real idx.fst hs]
    exact exists_congr fun _ => and_comm
  have tags : GhNormChartTags (M:=M) w R f g H L G D b :=
    ⟨nb,nbr,nD,nDr,m,mr,mp,nbe,nDe,fun u ur => (data u ur).trans (lane u f),
      fun u ur => (show (∀ i, M.mem i u ↔ M.mem i m) ↔ u=m from ⟨Z.1.eq_of_same_members u m,fun h => h ▸ fun _ => Iff.rfl⟩).trans ((mk u ur).trans (lane u g))⟩
  have incl : M.MemberSubset R D := fun z zr =>
    ja_seed_l S₀ (ZF.models_kpi_l Z) ja.2 z (seed.transitive R rs z zr)
  have frame : GhNormActualFrame Z R I H B P S₀ γ D b := ⟨hs,br,cone,seed,ja,ob,bD,incl⟩
  refine ⟨H,γ,b,?_,P,S₀,D,T,L,G,frame,raw,tags,sT,γT,A₀,aT,F,fT,W,wT,cert,entry,ge⟩
  apply (gh_norm_admitted_pass_iff Z _ w R I x f g H).mpr
  refine ⟨r,E,rr,hard.1.1,?_,hard.1.2.1,hard.1.2.2.1⟩
  intro z zr
  have eq c (cp : GhCodePair w f g r z c) := (reads z zr).trans
    (gh_norm_actual_packet_reads Z real idx hs xr raw tags rr zr cp).symm
  constructor
  · intro ze
    obtain ⟨c,cp⟩ := gh_codePair_exists Z real.1 idx (rf r rr) (rf z zr)
    exact ⟨c,(real.2 c).mpr (fn0_function_l K cp.1),cp,(eq c cp).mp ze⟩
  · rintro ⟨c,_,cp,v⟩
    exact (eq c cp).mpr v

#print axioms gh_norm_hard_actual_raw
end UltimateL.Intro.RankMarker