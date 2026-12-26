import UBDerivedCanonicalReal
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W E : Structure.{0}} (ZW : W.Models ZF) (ZE : E.Models ZF)
local_alias "KW" => ZF.modelsKP ZW
local_alias "J" => kp_pair_l KW
local_alias "KE" => ZF.modelsKP ZE
local_alias "I" => kp_pair_l KE
set_option maxHeartbeats 3500000

/-- Upward closure of the union of all actual accepted prefix
filters. Domain length may decrease on weakening, so just taking
the literal union would not yet be a full-product filter. -/
def VpAuxUnion (ZW : W.Models ZF) (j : FullMap W E) (P : W.Domain) (G : E.Domain→Prop) (p : W.Domain) : Prop :=
  W.mem p P∧∃ z n H q,G z∧KPair_d E z (j.map n) H∧E.mem (j.map q) H∧Fp_le_d (kp_pair_l (ZF.modelsKP ZW)) q p

include ZW ZE in
theorem vp_aux_union_generic (j : FullMap W E) {ω A A₀ P L F B : W.Domain} {Q U : E.Domain} {G : E.Domain→Prop}
    (hw : W.IsOmega ω) (fa : W.IsSetFunctionFromTo J A ω A₀)
    (prod : Fp_product_d ZW ω A P L) (table : W.IsSetFunctionFromTo J F ω B)
    (rows : ∀ n t,Entry_d W n t F→VpPrefixRow ZW ω A n t)
    (qs : ∀ p,E.mem p Q↔VpAuxState (j.map ω) (j.map F) p)
    (order : ∀ q p,Entry_d E q p U↔E.mem q Q∧E.mem p Q∧VpAuxLower ZE q p)
    (gen : Generic_d E Q U Q G)
    (hits : ∀ D,Dense_set_d W P L P D→∃ z n H a,G z∧KPair_d E z (j.map n) H∧E.mem (j.map a) H∧W.mem a D) :
    Generic_d W P L P (VpAuxUnion ZW j P G) := by
  -- Keep the existing public parameter for compatibility.
  have _ := fa
  have _ := hw
  have state z (gz : G z) := (vp_aux_state_read ZW ZE j prod table rows).mp ((qs z).mp (gen.proper z gz).1)
  have each {z n H q} (gz : G z) (pair : KPair_d E z (j.map n) H) (qh : E.mem (j.map q) H) : W.mem q P := by
    obtain ⟨n',H',C,S,hn,pt,stage,hs,g⟩ := state z gz
    obtain ⟨_,rfl⟩ := kpair_injective_l E pair pt
    exact (prod.conditions q).mpr ⟨n',hn,(stage.conditions q).mp (j.mem.mp (hs _ qh))⟩
  have put {z n H q} (gz : G z) (pair : KPair_d E z (j.map n) H) (qh : E.mem (j.map q) H) : VpAuxUnion ZW j P G q :=
    ⟨each gz pair qh,z,n,H,q,gz,pair,qh,Fp_le_d.refl_l J q⟩
  have proper p (gp : VpAuxUnion ZW j P G p) : W.mem p P∧p≠P := ⟨gp.1,fun eq=>KP.mem_irrefl_d KW P (eq ▸ gp.1)⟩
  have inh : ∃ p,VpAuxUnion ZW j P G p := by
    obtain ⟨z,gz⟩ := gen.inhabited
    obtain ⟨n,H,C,S,hn,pt,stage,hs,g⟩ := state z gz
    obtain ⟨q,qh⟩ := g.inhabited
    exact ⟨q,put gz pt qh⟩
  have up p q (hp : VpAuxUnion ZW j P G p) (hq : W.mem q P) (pq : Entry_d W p q L) : VpAuxUnion ZW j P G q := by
    obtain ⟨_,z,n,H,t,gz,pt,th,tp⟩ := hp
    exact ⟨hq,z,n,H,t,gz,pt,th,tp.trans_l J ((prod.order p q).mp pq).2.2⟩
  have dir p q (hp : VpAuxUnion ZW j P G p) (hq : VpAuxUnion ZW j P G q) : ∃ r,VpAuxUnion ZW j P G r∧Entry_d W r p L∧Entry_d W r q L := by
    obtain ⟨pp,z,n,H,t,gz,pt,th,tp⟩ := hp
    obtain ⟨qp,z',n',H',t',gz',pt',th',tq⟩ := hq
    obtain ⟨u,gu,uz,uz'⟩ := gen.directed z z' gz gz'
    obtain ⟨m,K₀,C,S,hm,pu,stage,ks,kg⟩ := state u gu
    obtain ⟨n₀,H₀,m₀,K',pz₀,pu₀,_,read⟩ := ((order u z).mp uz).2.2
    obtain ⟨_,rfl⟩ := kpair_injective_l E pt pz₀
    obtain ⟨_,rfl⟩ := kpair_injective_l E pu pu₀
    obtain ⟨a,ak,at'⟩ := read (j.map t) th
    obtain ⟨a₀,_,rfl⟩ := (j.full C a).mp (ks _ ak)
    obtain ⟨n₁,H₁,m₁,K'',pz₁,pu₁,_,read'⟩ := ((order u z').mp uz').2.2
    obtain ⟨_,rfl⟩ := kpair_injective_l E pt' pz₁
    obtain ⟨_,rfl⟩ := kpair_injective_l E pu pu₁
    obtain ⟨b,bk,bt'⟩ := read' (j.map t') th'
    obtain ⟨b₀,_,rfl⟩ := (j.full C b).mp (ks _ bk)
    obtain ⟨c,ck,ca,cb⟩ := kg.directed a₀ b₀ ak bk
    have cp := (((stage.order c a₀).mp ca).2.2.trans_l J ((vp_fp_le_image ZW ZE j).mpr at')).trans_l J tp
    have cq := (((stage.order c b₀).mp cb).2.2.trans_l J ((vp_fp_le_image ZW ZE j).mpr bt')).trans_l J tq
    exact ⟨c,put gu pu ck,(prod.order c p).mpr ⟨each gu pu ck,pp,cp⟩,(prod.order c q).mpr ⟨each gu pu ck,qp,cq⟩⟩
  refine ⟨proper,inh,up,dir,?_⟩
  intro p gp D dense
  obtain ⟨D',gd,rd⟩ := dense_globalize_l ZW (prod.order_l ZW) (proper p gp).1 dense
  obtain ⟨z,n,H,a,gz,pt,ah,aD⟩ := hits D' gd
  have ga := put gz pt ah
  rcases ((rd a).mp aD).2.2 with no|yes
  · obtain ⟨b,gb,ba,bp⟩ := dir a p ga gp
    exact (no ⟨b,⟨(proper b gb).1,(proper b gb).2,ba⟩,bp⟩).elim
  · exact ⟨a,ga,yes.2⟩

include ZW ZE in
/-- Each accepted prefix is exactly the projection of the full union.
Inclusion of two genuine ground generics is equality, by the
compatibility characterization, not by an assumed chain closure. -/
theorem vp_aux_union_projection (j : FullMap W E) {ω A A₀ P L n C S : W.Domain} {G : E.Domain→Prop} {z H : E.Domain}
    (hw : W.IsOmega ω) (fa : W.IsSetFunctionFromTo J A ω A₀)
    (prod : Fp_product_d ZW ω A P L) (stage : Fp_prefix_d ZW ω A n C S) (hn : W.mem n ω)
    (gz : G z) (pair : KPair_d E z (j.map n) H) (small : Generic_d W C S C (fun q=>E.mem (j.map q) H))
    (gen : Generic_d W P L P (VpAuxUnion ZW j P G)) :
    ∀ p,W.mem p C→(E.mem (j.map p) H↔Fp_project_d J C (VpAuxUnion ZW j P G) p) := by
  -- Keep the existing public parameter for compatibility.
  have _ := ZE
  have projected := prod.project_generic_l ZW hw hn fa stage gen
  have sub p (hp : E.mem (j.map p) H) : Fp_project_d J C (VpAuxUnion ZW j P G) p := by
    have pc := (small.proper p hp).1
    exact ⟨pc,p,⟨(prod.conditions p).mpr ⟨n,hn,(stage.conditions p).mp pc⟩,z,n,H,p,gz,pair,hp,Fp_le_d.refl_l J p⟩,Fp_le_d.refl_l J p⟩
  intro p pC
  refine ⟨sub p,fun h=>?_⟩
  apply ((small.mem_iff_compatible_l ZW (stage.order_l ZW) pC)).mpr
  intro q qh
  obtain ⟨r,hr,rq,rp⟩ := projected.directed q p (sub q qh) h
  exact ⟨r,⟨(projected.proper r hr).1,(projected.proper r hr).2,rq⟩,rp⟩

#print axioms vp_aux_union_generic
#print axioms vp_aux_union_projection
end UltimateL.HODSeat.RelativeDegree.Vopenka
