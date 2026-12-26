import ColumnZhuStablePacketCapture
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open UltimateL.Intro.WeakCollapse UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {W X:Structure.{0}}(CW:W.Models ZFC)(ZX:X.Models ZF)
local_alias "Z" => ZFC.models_zf_l CW
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w lam K P R:W.Domain}{f:X.Domain}(j:FullMap W X)
local notation "G" => (fun p=>X.mem (j.map p) f)
local_alias "E" => extension_l W Z P R P (fun p=>X.mem (j.map p) f)
variable (e:FullMap W E)
local notation "Stage" => OrdinaryHCStage (w:=w) (δ:=lam) CW e
set_option maxHeartbeats 8500000

/-- In the actual inverse collapse source, the fixed eighteen-slot
continuation packet is born at one bounded native stage: its first
fourteen fields are actual ground values; the last three reals and
one real code for its analytic condition belong to literal R*.
The entire symmetric real space is not assumed to be born there. -/
theorem zhu_stable_packet_birth (hw:W.IsOmega w)(ol:W.IsOrdinal lam)
    (high:Levy Z w lam K P R)(gen:Generic_d W P R P G)
    (eg:∀a,Gval_d W P R P G a (e.map a))
    (r:FullMap E X)(rg:∀a y,Gval_d W P R P G a y→r.map y=j.map a)
    {a:Fin 18→X.Domain}{η:W.Domain}{Rstar Q V τ deck packet:X.Domain}
    (wEq:j.map w=a 0)
    (ground:∀i:Fin 14,∃v:W.Domain,j.map v=a ⟨i.val,by omega⟩)
    (pos:ZhuStablePosetRead ZX (a 0) Rstar (a 1) (a 3) (a 4) (a 5) (a 6) Q V τ)
    (pq:X.mem (a 14) Q)
    (xr:X.mem (a 15) Rstar)(fr:X.mem (a 16) Rstar)(gr:X.mem (a 17) Rstar)
    (typed:∀x,X.mem x Rstar→Fn0_d (j.map w) (j.map w) x)
    (born:∀x,X.mem x Rstar→VpNativeBoundedReal Z j w lam f x)
    (pack:Rt_tuple_d a deck)(pp:KPair_d X packet (j.map η) deck):
    ∃s:Stage,∃b:Fin 18→s.model.Domain,∃d p,
      (∀i,r.map (s.i.map (b i))=a i)∧Rt_tuple_d b d∧
      KPair_d s.model p (s.j.map η) d∧r.map (s.i.map d)=deck∧r.map (s.i.map p)=packet:=by
  have hp:EffAnalyticOnly ZX (a 0) Rstar (a 1) (a 3) (a 4) (a 14)∧
    EffOldTreeCode (a 0) Rstar (a 3) (a 5) (a 6) (a 14):=(pos.1 _).mp pq
  obtain ⟨c,cr,code⟩:=hp.2
  obtain ⟨s,_c0,_,_⟩:=vp_native_bound_stage_of_real CW ZX j e hw ol high gen eg r rg (typed c cr) (born c cr)
  let v:Fin 4→X.Domain:=fun i=>[c,a 15,a 16,a 17].get i
  have vr:∀i,X.mem (v i) Rstar:=by
    intro i
    exact Fin.cases cr (Fin.cases xr (Fin.cases fr (Fin.cases gr (fun i=>i.elim0)))) i
  obtain ⟨t,_,br⟩:=zhu_bounded_real_deck CW ZX j e hw ol high gen eg r rg s v
    (fun i=>typed _ (vr i)) (fun i=>born _ (vr i))
  let k:FullMap t.model X:=t.i.composed r
  let ZT:=ZFC.models_zf_l t.zfc
  have kg x:k.map (t.j.map x)=j.map x:=by
    change r.map (t.i.map (t.j.map x))=j.map x
    rw [t.square]
    exact rg x _ (eg x)
  obtain ⟨F,pF⟩:=ground 3
  obtain ⟨idx,pi⟩:=ground 5
  obtain ⟨o,po⟩:=ground 6
  obtain ⟨c1,ce,_⟩:=br 0
  have ce':k.map c1=c:=ce
  have pins (i:Fin 18)(hi:i≠14):∃b:t.model.Domain,k.map b=a i:=by
    by_cases lt:i.val<14
    · obtain ⟨b,be⟩:=ground ⟨i.val,lt⟩
      exact ⟨t.j.map b,(kg b).trans be⟩
    · have lt':14<i.val:=by
        have ne:i.val≠14:=fun h=>hi (Fin.ext h)
        omega
      let m:Fin 4:=⟨i.val-14,by omega⟩
      have mi:m.val=1∨m.val=2∨m.val=3:=by change i.val-14=1∨i.val-14=2∨i.val-14=3; omega
      obtain ⟨b,be,_⟩:=br m
      have val:v m=a i:=by
        rcases mi with h|h|h
        · have m1:m=1:=Fin.ext h
          have i1:i=15:=Fin.ext (by change i.val=15; change i.val-14=1 at h; omega)
          rw [m1,i1];rfl
        · have m2:m=2:=Fin.ext h
          have i2:i=16:=Fin.ext (by change i.val=16; change i.val-14=2 at h; omega)
          rw [m2,i2];rfl
        · have m3:m=3:=Fin.ext h
          have i3:i=17:=Fin.ext (by change i.val=17; change i.val-14=3 at h; omega)
          rw [m3,i3];rfl
      exact ⟨b,be.trans val⟩
  have pw:(k.map (t.j.map w))=a 0:=(kg w).trans wEq
  have pf:(k.map (t.j.map F))=a 3:=(kg F).trans pF
  have pn:(k.map (t.j.map idx))=a 5:=(kg idx).trans pi
  have p1:(k.map (t.j.map o))=a 6:=(kg o).trans po
  have code':∀s,X.mem s (a 3)→(X.mem s (a 14)↔∃i,X.mem i (a 0)∧
      Rd_entry_d s i (a 5)∧Rd_entry_d i (a 6) (k.map c1)):=ce'.symm ▸ code
  obtain ⟨b,d,p,pins,pk,kp,de,pe⟩:=zhu_stable_packet_capture ZT ZX k pw pf pn p1 hp.1.1.1 code' pins pack
    ((kg η).symm ▸ pp)
  exact ⟨t,b,d,p,pins,pk,kp,de,pe⟩
#print axioms zhu_stable_packet_birth
end UltimateL.RouteCol
