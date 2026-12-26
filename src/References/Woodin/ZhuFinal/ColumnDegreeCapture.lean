import ColumnDegreeBranch
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (U : M.Models ZF)
local_alias "K" => ZF.modelsKP U
local_alias "J" => kp_pair_l K

set_predicate LeftPrefix / leftPrefix_m (w α Q f x s) in M using U.1 :=
  ⟪∀ i ∈ w, ∀ u ∈ Q, ∀ z ∈ w, ∀ h ∈ α, ∀ a ∈ w,
    rd_entry0_sat_l(i,u,s) → kpair0_sat_l(u,z,h) → rd_entry0_sat_l(i,a,x) →
      rd_entry0_sat_l(z,a,f)⟫

theorem leftPrefix_bounded {n} (w α Q f x s : Term n) :
    (leftPrefix_m w α Q f x s).IsDelta0 :=
  .forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (.imp (kpair0_delta_l ..)
      (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))))))

include U in
theorem left_prefix_tree {w α Q F T f x : M.Domain} (tr : Tree_d F T) :
    ∃ C, Tree_d F C ∧ ∀ s, M.mem s C ↔ M.mem s T ∧ LeftPrefix w α Q f x s := by
  obtainₛ C,read := ⟪s ∈ T | LeftPrefix(w,α,Q,f,x,s)⟫ using J
  refine ⟨C,⟨fun s sc=>tr.1 s ((read s).mp sc).1,?_⟩,read⟩
  intro s sc p pf sub
  obtain ⟨st,left⟩ := (read s).mp sc
  exact (read p).mpr ⟨tr.2 s st p pf sub,fun i iw u uq z zw h ha a aw iu zp ia=>
    left i iw u uq z zw h ha a aw (entry_mono sub iu) zp ia⟩

variable {N : Structure.{0}} (W : N.Models ZF) (e : FullMap N M)
local_alias "I" => kp_pair_l (ZF.modelsKP W)

include W U in
theorem left_prefix_image {w α Q f x s : N.Domain} :
    LeftPrefix w α Q f x s ↔ LeftPrefix (e.map w) (e.map α) (e.map Q) (e.map f) (e.map x) (e.map s) := by
  let ρ : Env N 6 := ⟨fun i=>[w,α,Q,f,x,s].get i,fun _=>w⟩
  exact (leftPrefix_sat_l W ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).symm.trans
    ((delta0_image_l e.map e.inj e.full (leftPrefix_bounded ..) ρ).trans
      (leftPrefix_sat_l U (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)))

theorem ordinal_pair_section_capture {w α Q F T x f g : N.Domain}
    (hw : N.IsOmega w) (ord : N.IsOrdinal α) (pq : N.IsCartesianProduct I Q w α)
    (fs : Fseq_space_d I w Q F) (tr : Tree_d F T)
    (xf : Fn0_d w w x) (idx : Kc_index_d I w f g)
    (yes : ∃ y c : M.Domain, Fn0_d (e.map w) (e.map w) y ∧
      GhCodePair (e.map w) (e.map f) (e.map g) (e.map x) y c ∧
      Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) (e.map T) c) :
    ∃ y c : N.Domain, Fn0_d w w y ∧ GhCodePair w f g x y c ∧
      Tp_projection_d I w w Q F T c := by
  obtain ⟨C,ct,read⟩ := left_prefix_tree W (w:=w) (α:=α) (Q:=Q) (f:=f) (x:=x) tr
  obtain ⟨y,c,yf,pair,b,bf,bb,bp⟩ := yes
  have ep := image_product_l (hEN:=U.1) (hPN:=KP.exists_pair K) e.map e.inj e.full pq
  have ix := idx.image_l W U e.map e.inj e.full hw
  have ex := (rq_fn_image_l W U e.map e.inj e.full ..).mp xf
  have fs' := image_fseq_l W U e.map e.inj e.full hw (image_omega_kp_l e.map e.inj e.full W K hw) fs
  have left : ∀ s, M.MemberSubset s b → LeftPrefix (e.map w) (e.map α) (e.map Q) (e.map f) (e.map x) s := by
    intro s sub i iw u uq z zw h ha a aw iu uz ia
    have ibu := entry_mono sub iu
    have iz := bp.2 i z |>.mpr ⟨u,h,ibu,uz⟩
    obtain ⟨v,ivw,iv⟩ := yf.2.1 i iw
    exact (pair.2 i iw a aw v ivw z zw ia iv iz).1
  have cb : Branch_d (e.map F) (e.map C) b := by
    intro s sf sub
    obtain ⟨t,tt,rfl⟩ := (e.full T s).mp (bb s sf sub)
    exact e.mem.mpr ((read t).mpr ⟨tt,(left_prefix_image U W e).mpr (left _ sub)⟩)
  obtain ⟨d,df,db⟩ := wellordered_branch_reflect W U e hw ord pq fs ct ⟨b,bf,cb⟩
  obtainₛ (point) a,af,ar := ⟪i ∈ w ↦ z ∈ w | ∃ u h, rd_entry0_sat_l(i,u,d) ∧ kpair0_sat_l(u,z,h)⟫ using I
  case value =>
    intro i iw
    obtain ⟨u,uq,iu⟩ := df.2.2 i iw
    obtain ⟨z,zw,h,ha,p⟩ := (pq u).mp uq
    refine ⟨z,zw,⟨u,h,iu,p⟩,?_⟩
    rintro z' ⟨u',h',iu',p'⟩
    obtain rfl := df.1.2 i u u' iu iu'
    exact (kpair_injective_l N p p').1
  have ap : N.IsLeftFunctionProjection I a d w w :=
    ⟨af,fun i z => ⟨fun iz=>((ar i z).mp iz).2,fun h=> (ar i z).mpr
      ⟨h.elim fun _ v=>v.elim fun _ p=>df.input_mem_of_pairMember p.1,h⟩⟩⟩
  obtainₛ (point) y',yf',yr := ⟪i ∈ w ↦ v ∈ w | ∃ z ∈ w, rd_entry0_sat_l(i,z,a) ∧ rd_entry0_sat_l(z,v,g)⟫ using I
  case value =>
    intro i iw
    obtain ⟨z,zw,iz⟩ := af.2.2 i iw
    obtain ⟨v,vw,zv⟩ := (fn0_function_l (ZF.modelsKP W) idx.snd).2.2 z zw
    refine ⟨v,vw,⟨z,zw,iz,zv⟩,?_⟩
    rintro v' ⟨z',_,iz',zv'⟩
    obtain rfl := af.1.2 i z z' iz iz'
    exact (fn0_function_l (ZF.modelsKP W) idx.snd).1.2 z v v' zv zv'
  refine ⟨y',a,fn0_of_function_l (ZF.modelsKP W) yf',⟨fn0_of_function_l (ZF.modelsKP W) af,?_⟩,
    d,df,fun t tf sub=>(read t).mp (db t tf sub) |>.1,ap⟩
  intro i iw a₀ aw v vw z zw ia iv iz
  obtain ⟨u,h,iu,p⟩ := ap.2 i z |>.mp iz
  have iu' : Rd_entry_d i u d := iu
  have uq : N.mem u Q := by
    obtain ⟨v,vq,iv⟩ := df.2.2 i iw
    exact (df.1.2 i u v iu iv).symm ▸ vq
  obtain ⟨s,sc,_,got⟩ := branch_prefix_contains_reads W hw fs df db [(i,u)] (by simpa using iu')
  have left' := (read s).mp sc |>.2
  have ff := left' i iw u uq z zw h (((pq u).mp uq).elim
    fun j hj=>by
      obtain ⟨jw,k,ka,pk⟩ := hj
      exact (kpair_injective_l N p pk).2.symm ▸ ka) a₀ aw (got (i,u) (by simp)) p ia
  obtain ⟨_,z',_,iz',gv⟩ := (yr i v).mp iv
  obtain rfl := af.1.2 i z z' iz iz'
  exact ⟨ff,gv⟩
#print axioms ordinal_pair_section_capture
end UltimateL.RouteCol
