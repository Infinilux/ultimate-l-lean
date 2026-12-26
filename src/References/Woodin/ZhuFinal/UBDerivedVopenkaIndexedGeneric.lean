import UBDerivedVopenkaOrdinal
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF) (S : M.Domain)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
local_alias "N" => hb_model_l Z S
local_alias "W" => hb_model_zf_l Z S
set_option maxHeartbeats 2000000

include Z in
theorem vp_ordinal_rows_edge {C a f L l : M.Domain}
    (ff : M.IsSetBijectionFromTo J f a C)
    (rows : ∀ i j,Rd_entry_d i j l ↔ ∃ p q,Rd_entry_d i p f ∧ Rd_entry_d j q f ∧ Rd_entry_d p q L)
    {i j p q : M.Domain} (ip : Rd_entry_d i p f) (jq : Rd_entry_d j q f) :
    Rd_entry_d i j l ↔ Rd_entry_d p q L := by
  constructor
  · intro h
    obtain ⟨p',q',ip',jq',pq⟩ := (rows i j).mp h
    obtain rfl := ff.1.1.1.2 i p p' ip ip'
    obtain rfl := ff.1.1.1.2 j q q' jq jq'
    exact pq
  · intro pq
    exact (rows i j).mpr ⟨p,q,ip,jq,pq⟩

include Z in
theorem vp_ordinal_rows_order {C a f L l z b : M.Domain}
    (ff : M.IsSetBijectionFromTo J f a C) (bz : Rd_entry_d b z f)
    (rows : ∀ i j,Rd_entry_d i j l ↔ ∃ p q,Rd_entry_d i p f ∧ Rd_entry_d j q f ∧ Rd_entry_d p q L)
    (order : Cond_order_d M C L z) : Cond_order_d M a l b := by
  refine ⟨?_,?_,?_⟩
  · intro i ia
    obtain ⟨p,pc,ip⟩ := ff.1.1.2.2 i ia
    exact (vp_ordinal_rows_edge Z ff rows ip ip).mpr (order.refl p pc)
  · intro i j k ia ja ka ij jk
    obtain ⟨p,pc,ip⟩ := ff.1.1.2.2 i ia
    obtain ⟨q,qc,jq⟩ := ff.1.1.2.2 j ja
    obtain ⟨r,rc,kr⟩ := ff.1.1.2.2 k ka
    exact (vp_ordinal_rows_edge Z ff rows ip kr).mpr
      (order.trans p q r pc qc rc ((vp_ordinal_rows_edge Z ff rows ip jq).mp ij)
        ((vp_ordinal_rows_edge Z ff rows jq kr).mp jk))
  · intro i ia ib
    obtain ⟨p,pc,ip⟩ := ff.1.1.2.2 i ia
    have pz := order.zero p pc ((vp_ordinal_rows_edge Z ff rows ip bz).mp ib)
    exact ff.1.2 i b z (pz ▸ ip) bz

theorem vp_ordinal_dense_image {A C q a f L l z b D : M.Domain}
    (od : Ob_d S A) (car : VpCarrier Z S A C) (ce : VpCanonicalEnum Z S C q a f)
    (dh : Hb_d S D) (bz : Rd_entry_d b z f)
    (rows : ∀ i j,Rd_entry_d i j l ↔ ∃ p q,Rd_entry_d i p f ∧ Rd_entry_d j q f ∧ Rd_entry_d p q L)
    (dense : Dense_set_d M a l b D) :
    ∃ E,Hb_d S E ∧ Dense_set_d M C L z E ∧
      ∀ p,M.mem p E ↔ ∃ i,M.mem i D ∧ Rd_entry_d i p f := by
  let e : FullMap N M := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    fun a y => ⟨fun h => ⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,
      fun ⟨b,h,eq⟩ => eq ▸ h⟩⟩
  have zfH : (N).Models ZF := W
  have extH : Extensional N := W.1
  let C' : (N).Domain := ⟨C,vp_carrier_hod Z od car⟩
  let f' : (N).Domain := ⟨f,vp_enum_hod Z S car ce⟩
  let D' : (N).Domain := ⟨D,dh⟩
  obtainₛ E,er := ⟪p ∈ C' | ∃ i ∈ D',rd_entry0_sat_l(i,p,f')⟫
  let ff := ce.1.2.1
  have ent (i p : (N).Domain) := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 i p f'
  have read p : M.mem p E.val ↔ ∃ i,M.mem i D ∧ Rd_entry_d i p f := by
    constructor
    · intro pe
      let p' : (N).Domain := ⟨p,ha_trans_l E.property pe⟩
      obtain ⟨_,i,id,ip⟩ := (er p').mp pe
      exact ⟨i.val,id,(ent i p').mp ip⟩
    · rintro ⟨i,id,ip⟩
      let p' : (N).Domain := ⟨p,ha_trans_l C'.property (ff.1.1.output_mem_of_pairMember ip)⟩
      let i' : (N).Domain := ⟨i,ha_trans_l D'.property id⟩
      exact (er p').mpr ⟨ff.1.1.output_mem_of_pairMember ip,i',id,(ent i' p').mpr ip⟩
  refine ⟨E.val,E.property,?_,read⟩
  refine ⟨?_,?_⟩
  · intro p pe
    obtain ⟨i,id,ip⟩ := (read p).mp pe
    exact ⟨ff.1.1.output_mem_of_pairMember ip,fun eq=>
      (dense.1 i id).2 (ff.1.2 i b z (eq ▸ ip) bz)⟩
  · intro p pc pnz
    obtain ⟨i,ia,ip⟩ := ff.2 p pc
    have inz : i≠b := fun eq=>pnz (ff.1.1.1.2 b p z (eq ▸ ip) bz)
    obtain ⟨j,jb,jd⟩ := dense.2 i ia inz
    obtain ⟨r,rc,jr⟩ := ff.1.1.2.2 j jb.1
    exact ⟨r,⟨rc,fun eq=>jb.2.1 (ff.1.2 j b z (eq ▸ jr) bz),
      (vp_ordinal_rows_edge Z ff rows jr ip).mp jb.2.2⟩,(read r).mpr ⟨j,jd,jr⟩⟩

theorem vp_indexed_point_generic {w R A C q a f L l z b O T U x : M.Domain}
    (real : Baire_d J w R) (sub : M.MemberSubset A R) (od : Ob_d S A) (xa : M.mem x A)
    (car : VpCarrier Z S A C) (ce : VpCanonicalEnum Z S C q a f)
    (law : VpOrder Z S A C L) (bottom : VpCode Z S A z O) (empty : ∀ y,¬ M.mem y O)
    (name : VpName Z S A C w T)
    (lh : Hb_d S l) (bh : Hb_d S b) (bz : Rd_entry_d b z f)
    (rows : ∀ i j,Rd_entry_d i j l ↔ ∃ p q,Rd_entry_d i p f ∧ Rd_entry_d j q f ∧ Rd_entry_d p q L)
    (digits : ∀ i k,Rd_entry_d i k U ↔ ∃ p,Rd_entry_d i p f ∧ Rd_entry_d p k T) :
    let a' : (N).Domain := ⟨a,ha_ordinal_l Z false S ce.1.1⟩
    let l' : (N).Domain := ⟨l,lh⟩
    let b' : (N).Domain := ⟨b,bh⟩
    Cond_order_d N a' l' b' ∧ ∃ H,M.MemberSubset H a ∧
      Generic_d N a' l' b' (fun q=>M.mem q.val H) ∧
      ∀ k,M.mem k x ↔ ∃ i,M.mem i H ∧ Rd_entry_d i k U := by
  intro a' l' b'
  let ff := ce.1.2.1
  have order := (hod_order_read Z S (C:=a') (L:=l') (z:=b')).mpr
    (vp_ordinal_rows_order Z ff bz rows (vp_order_valid Z car law bottom empty))
  refine ⟨order,?_⟩
  obtain ⟨C',L',z',hc,hl,hz,ord,_⟩ := vp_actual_hod_generic Z od xa car law bottom empty
  obtain ⟨F,Fsub,point,gen⟩ := vp_point_actual_filter Z S od xa car law bottom empty hc hl hz
  have ffilt := (hod_generic_read Z S ord).mp ⟨gen,hc.symm ▸ Fsub⟩
  rw [hc,hl,hz] at ffilt
  obtainₛ H,hr := ⟪i ∈ a | ∃ p ∈ F,rd_entry0_sat_l(i,p,f)⟫
  have Hsub : M.MemberSubset H a := fun i ih=>((hr i).mp ih).1
  have read i p (ip : Rd_entry_d i p f) : M.mem i H ↔ M.mem p F := by
    constructor
    · intro ih
      obtain ⟨_,q,qF,iq⟩ := (hr i).mp ih
      exact ff.1.1.1.2 i q p iq ip ▸ qF
    · intro pf
      exact (hr i).mpr ⟨ff.1.1.input_mem_of_pairMember ip,p,pf,ip⟩
  have filt : VpFilter a l b H := by
    refine ⟨Hsub,fun h=>ffilt.1.2.1 ((read b z bz).mp h),?_,?_,?_⟩
    · obtain ⟨p,pf⟩ := ffilt.1.2.2.1
      obtain ⟨i,ia,ip⟩ := ff.2 p (Fsub p pf)
      exact ⟨i,(read i p ip).mpr pf⟩
    · intro i ih j ja ij
      obtain ⟨p,pc,ip⟩ := ff.1.1.2.2 i (Hsub i ih)
      obtain ⟨q,qc,jq⟩ := ff.1.1.2.2 j ja
      exact (read j q jq).mpr (ffilt.1.2.2.2.1 p ((read i p ip).mp ih) q qc
        ((vp_ordinal_rows_edge Z ff rows ip jq).mp ij))
    · intro i ih j jh
      obtain ⟨p,pc,ip⟩ := ff.1.1.2.2 i (Hsub i ih)
      obtain ⟨q,qc,jq⟩ := ff.1.1.2.2 j (Hsub j jh)
      obtain ⟨r,rf,rp,rq⟩ := ffilt.1.2.2.2.2 p ((read i p ip).mp ih) q ((read j q jq).mp jh)
      obtain ⟨k,ka,kr⟩ := ff.2 r (Fsub r rf)
      exact ⟨k,(read k r kr).mpr rf,(vp_ordinal_rows_edge Z ff rows kr ip).mpr rp,
        (vp_ordinal_rows_edge Z ff rows kr jq).mpr rq⟩
  have hit : ∀ D,Hb_d S D→Dense_set_d M a l b D→∃ i,M.mem i H∧M.mem i D := by
    intro D dh dd
    obtain ⟨E,eh,ed,er⟩ := vp_ordinal_dense_image Z S od car ce dh bz rows dd
    obtain ⟨p,pf,pe⟩ := ffilt.2 E eh ed
    obtain ⟨i,id,ip⟩ := (er p).mp pe
    exact ⟨i,(read i p ip).mpr pf,id⟩
  refine ⟨H,Hsub,((hod_generic_read Z S order).mpr ⟨filt,hit⟩).1,?_⟩
  intro k
  constructor
  · intro kx
    obtain ⟨n,m,pair⟩ := ((real.2 x).mp (sub x xa)).1.1 k kx
    obtain ⟨p,u,pp,up,pu⟩ := (vp_point_realizes Z real od sub xa car name n m).mp ⟨k,pair,kx⟩
    obtain ⟨i,ia,ip⟩ := ff.2 p pp.1
    exact ⟨i,(read i p ip).mpr ((point p).mpr pp),
      (digits i k).mpr ⟨p,ip,kpair_unique_l M Z.1 up pair ▸ pu⟩⟩
  · rintro ⟨i,ih,ik⟩
    obtain ⟨p,ip,pk⟩ := (digits i k).mp ik
    obtain ⟨n,m,pair,_⟩ := (name.1 p k).mp pk
    obtain ⟨u,up,ux⟩ := (vp_point_realizes Z real od sub xa car name n m).mpr
      ⟨p,k,(point p).mp ((read i p ip).mp ih),pair,pk⟩
    exact kpair_unique_l M Z.1 up pair ▸ ux

#print axioms vp_ordinal_rows_order
#print axioms vp_ordinal_dense_image
#print axioms vp_indexed_point_generic
end UltimateL.HODSeat.RelativeDegree.Vopenka
