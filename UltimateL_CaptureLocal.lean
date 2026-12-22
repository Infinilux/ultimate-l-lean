import UltimateL_CaptureConstants

namespace UltimateL.CaptureModel
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Stationary
open UltimateL.Prelim

universe u
variable {M : Structure.{u}} {r : M.Domain → M.Domain → Prop}
    {n m k : Nat} {A X Y U x y z ω κ W R G B T D : M.Domain}

variable {θ δ b E F V S m₀ : M.Domain}
local notation "rd(" W ")" => (fun x y => Rd_entry_d x y W)
local notation "pairs(" Z ")" => kp_pair_l (ZF.modelsKP Z)

/-- Only these two closure properties are used in transporting the
trace through the upper hull. Both are absolute bounded predicates. -/
set_predicate LocalClosure / localClosureCode (B Y) in M :=
  ⟪Y ⊆ B ∧ ∀ x ∈ Y, ∀ y ∈ Y,
    (∀ p ∈ B, kpair0_sat_l(p, x, y) → p ∈ Y) ∧
    ((∃ z ∈ B, rd_entry0_sat_l(x, z, y)) → ∃ z ∈ Y, rd_entry0_sat_l(x, z, y))⟫

theoremₛ localClosureCode_delta_l (B Y : Term n) : (localClosureCode B Y).IsDelta0 :=
  .conj (.atom ..) (.forallMem _ (.forallMem _ (.conj
    (.forallMem _ (.imp (kpair0_delta_l ..) (.mem ..)))
    (.imp (.existsMem _ (rd_entry0_delta_l ..)) (.existsMem _ (rd_entry0_delta_l ..))))))

/-- Lower-rank agreement, with the rank hierarchy supplied by its graph F. -/
set_predicate LocalEnd / localEndCode (δ B F Y H) in M :=
  ⟪H ⊆ Y ∧ ∀ β ∈ H, β ∈ δ → ∀ U ∈ B, rd_entry0_sat_l(β, U, F) →
    ∀ x ∈ Y, x ∈ U → x ∈ H⟫

theoremₛ localEndCode_delta_l (δ B F Y H : Term n) : (localEndCode δ B F Y H).IsDelta0 :=
  .conj (.atom ..) (.forallMem _ (.imp (.mem ..) (.forallMem _
    (.imp (rd_entry0_delta_l ..) (.forallMem _ (.imp (.mem ..) (.mem ..)))))))

section
variable (tr : M.TransitiveSet A) (ne : Nonempty {x // M.mem x A}) (ext : Extensional M)
include tr ext

theorem relative_closure (b y : (rt_model_l A ne).Domain) :
    LocalClosure b y ↔ LocalClosure b.val y.val := by
  transferₛ via tr

theorem relative_end (d b f y h : (rt_model_l A ne).Domain) :
    LocalEnd d b f y h ↔ LocalEnd d.val b.val f.val y.val h.val := by
  transferₛ via tr

omit ext in
theorem relative_capture (e y : (rt_model_l A ne).Domain) :
    Ch_capture_d e y ↔ Ch_capture_d e.val y.val := by
  transferₛ via tr
end

theorem localClosure_of_elem (K : M.Models KP) (tb : M.TransitiveSet B)
    (ey : Elem M r B Y) : LocalClosure B Y := by
  refine ⟨ey.1,?_⟩
  intro t ht g hg
  let a := push t (fun _ : Fin 1 => g)
  have ay : ∀ i, M.mem (a i) Y := push_mem ht (fun _ => hg)
  constructor
  · intro p pb hp
    obtain ⟨q,qy,s⟩ := (tarskiVaught M r B Y ey.1).mp ey (.ordered 0 1 2) a ay
      ⟨p,pb,(sat_ordered tb (push p a) 0 1 2 pb).mpr hp⟩
    have hq : KPair_d M q t g := (sat_ordered tb (push q a) 0 1 2 (ey.1 _ qy)).mp s
    exact (kpair_unique_l M K.1 hq hp) ▸ qy
  · rintro ⟨z,zb,p,hp,pg⟩
    have pb := tb _ (ey.1 _ hg) _ pg
    let φ : Form 3 := .ex (.conj (.mem 0 3) (.ordered 0 2 1))
    have sat : Sat M r B φ (push z a) := by
      rw [show φ = .ex (.conj (.mem 0 3) (.ordered 0 2 1)) from rfl,Sat]
      exact ⟨p,pb,pg,(sat_ordered tb (push p (push z a)) 0 2 1 pb).mpr hp⟩
    obtain ⟨x,xy,s⟩ := (tarskiVaught M r B Y ey.1).mp ey φ a ay ⟨z,zb,sat⟩
    rw [show φ = .ex (.conj (.mem 0 3) (.ordered 0 2 1)) from rfl,Sat] at s
    obtain ⟨u,ub,ug,ordered⟩ := s
    exact ⟨x,xy,u,(sat_ordered tb _ 0 2 1 ub).mp ordered,ug⟩

theorem localEnd_iff (Z : M.Models ZF) (vr : V_d pairs(Z) δ R)
    (rb : Sub M R B) (levels : ∀ β, M.mem β δ → ∀ U, Rd_entry_d β U F ↔ V_d pairs(Z) β U) :
    LocalEnd δ B F Y X ↔ EndExt M δ (V_d pairs(Z)) Y X := by
  constructor
  · rintro ⟨s,h⟩
    refine ⟨s,?_⟩
    rintro x ⟨β,bx,bd,U,vu,xu⟩ xy
    exact h β bx bd U (rb _ (ZF.v_mem_l _ Z vu vr bd)) ((levels _ bd _).mpr vu) x xy xu
  · rintro ⟨s,h⟩
    exact ⟨s,fun β bx bd U _ e x xy xu => h x ⟨β,bx,bd,U,(levels _ bd _).mp e,xu⟩ xy⟩

theorem localPairs (Z : M.Models ZF) (rank : V_d pairs(Z) δ R) (lim : M.IsLimitOrdinal δ)
    (rb : Sub M R B) (e : LocalClosure B Y) (t : Trace M Y R T) :
    PairClosed M T := by
  intro x y hx hy
  obtain ⟨p,hp⟩ := (pairs(Z)).total x y
  have pr := ZF.v_kpair_mem_l Z lim rank (t.right _ hx) (t.right _ hy) hp
  exact ⟨p,(t _).mpr ⟨(e.2 _ (t.left _ hx) _ (t.left _ hy)).1 p (rb _ pr) hp,pr⟩, hp⟩

theorem localGraphValue {δ : M.Domain}
    (Z : M.Models ZF) (rank : V_d (kp_pair_l (ZF.modelsKP Z)) δ R)
    (lim : M.IsLimitOrdinal δ) (ta : M.TransitiveSet A) (tb : M.TransitiveSet B)
    (rb : Sub M R B) (ba : Sub M B A)
    (ex : Elem M rd(W) A X) (ey : LocalClosure B Y)
    (contain : ∀ v, M.mem v X → M.mem v B → M.mem v Y)
    (win : Windows M X R B)
    {P : (Fin 1 → M.Domain) → Prop} (pr : Packed M rd(W) A X T P)
    (ty : Trace M Y R T) (zr : M.mem z R)
    (pz : P (fun _ => z)) (uniq : ∀ x, M.mem x A → P (fun _ => x) → x = z) :
    M.mem z Y := by
  obtain ⟨t,ht,Q,q,eval⟩ := pr
  obtain ⟨p,hp⟩ := (kp_pair_l (ZF.modelsKP Z)).total t z
  have ptr := ZF.v_kpair_mem_l Z lim rank (ty.right _ ht) zr hp
  have pb := rb _ ptr
  have tb' := rb _ (ty.right _ ht)
  have zb := rb _ zr
  obtain ⟨U,ux,pu,window⟩ := win _ ptr
  let slots : Fin 2 → Fin 3 := push 0 (fun _ => 1)
  have rel := ((q.reindex slots).conj (Presented.ofSat (.ordered 2 0 1))).ex.ex
  obtain ⟨g,gx,gb,hg⟩ := restrictedSet Z ta ba ex ux window rel
  have pg : M.mem p g := by
    apply (hg p).mpr
    refine ⟨pu,z,ba _ zb,t,ba _ tb',?_,(sat_ordered ta _ 2 0 1 (ba _ pb)).mpr hp⟩
    have eq : (fun i => push t (push z (fun _ : Fin 1 => p)) (slots i)) =
        push t (fun _ : Fin 1 => z) := by
      funext i
      exact Fin.cases rfl (fun j => by simp only [slots,push_succ]; rfl) i
    rw [eq,eval]
    exact pz
  have gy := contain _ gx gb
  obtain ⟨x,xy,u,hu,ug⟩ := (ey.2 t (ty.left _ ht) g gy).2 ⟨z,zb,p,hp,pg⟩
  have ub := tb _ gb _ ug
  obtain ⟨_,b,_,c,_,qc,hc⟩ := (hg u).mp ug
  have hbc : KPair_d M u c b := (sat_ordered ta _ 2 0 1 (ba _ ub)).mp hc
  obtain ⟨rfl,rfl⟩ := (kp_pair_l (ZF.modelsKP Z)).injective hu hbc
  have eq : (fun i => push t (push x (fun _ : Fin 1 => u)) (slots i)) =
      push t (fun _ : Fin 1 => x) := by
    funext i
    exact Fin.cases rfl (fun j => by simp only [slots,push_succ]; rfl) i
  have px := (eval (fun _ => x)).mp (eq ▸ qc)
  exact uniq x (ba _ (ey.1 _ xy)) px ▸ xy

theorem Dcl.trace_local {δ H : M.Domain} (Z : M.Models ZF)
    (rank : V_d (kp_pair_l (ZF.modelsKP Z)) δ R)
    (lim : M.IsLimitOrdinal δ) (ta : M.TransitiveSet A) (tb : M.TransitiveSet B)
    (rb : Sub M R B) (ba : Sub M B A)
    (ex : Elem M rd(W) A X) (ey : LocalClosure B Y) (ne : ∃ x, M.mem x T)
    (contain : ∀ v, M.mem v X → M.mem v B → M.mem v Y)
    (win : Windows M X R B)
    (ty : Trace M Y R T) (un : M.IsUnionOfTwo U X T) (d : Dcl M rd(W) A U H) :
    Trace M H R T := by
  have sa := ty.right.trans (rb.trans ba)
  have ua : Sub M U A := fun v h => ((un _).mp h).elim (ex.1 v) (sa v)
  have pair := localPairs Z rank lim rb ey ty
  intro z
  constructor
  · intro hz
    exact ⟨d.base ua z ((un _).mpr (Or.inr hz)),ty.right _ hz⟩
  · rintro ⟨hz,zr⟩
    obtain ⟨_,pr,_,pz,uniq⟩ := Presented.dclValue ((d z).mp hz)
    have h := Packed.ofUnion (ZF.modelsKP Z) ta sa ne pair un pr
    exact (ty z).mpr ⟨localGraphValue Z rank lim ta tb rb ba ex ey contain win h ty zr pz uniq,zr⟩

variable {C : M.Models ZFC} {k : Kind} {J : M.Domain} {names : List M.Domain}
local notation "I₀" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

theorem local_capture_lift (hw : M.IsOmega ω) (std : Omega_std_d ω)
    (above : M.mem ω δ) (reg : M.IsRegularCardinal I₀ δ)
    (rank : V_d I₀ b B) (vr : V_d I₀ δ R) (db : M.mem δ b)
    (ba : Sub M B A) (below : Sub M E R)
    (va : V_d I₀ θ A) (lim : M.IsLimitOrdinal θ)
    (rel : M.IsSetRelationOn I₀ V A) (wo : M.IsSetCodedWellOrder I₀ V A)
    (hx : XCond I₀ k ω δ rd(V) A names X)
    (tr : Trace M X B J) (good : ∃ N, LocalClosure B N ∧ Small I₀ k ω δ N ∧
      EndExt M δ (V_d I₀) N J ∧ Ch_capture_d E N) (ox : M.mem ω X)
    (rx : M.mem R X) (pow : M.IsPowerSetOf B R) :
    ∃ Y, XCond I₀ k ω δ rd(V) A names Y ∧ EndExt M δ (V_d I₀) Y X ∧ Ch_capture_d E Y := by
  let Z := ZFC.models_zf_l C
  obtain ⟨N, en, sn, ext, cap⟩ := good
  obtain ⟨U, tu⟩ := KP.intersection_exists_d (ZF.modelsKP Z) N R
  have seed : Trace M N R U := tu
  obtain ⟨D,Y,un,d,xh,_,hy⟩ := dcl_hull C hw std above reg.isCardinal va lim rel wo hx
    (sn.mono Z seed.left) (seed.left.trans (Sub.trans en.1 ba))
  have rb : Sub M R B := fun x h => (pow x).mpr (v_transitive_l I₀ vr _ h)
  have orank := ZF.v_ordinal_mem_l _ Z vr above
  have ne := (tu ω).mpr ⟨ext.1 _ ((tr ω).mpr ⟨ox,rb _ orank⟩),orank⟩
  have eq := d.trace_local Z vr reg.isLimitOrdinal (v_transitive_l I₀ va) (v_transitive_l I₀ rank)
    rb ba hx.1 en ⟨ω,ne⟩ (fun v xv vb => ext.1 _ ((tr v).mpr ⟨xv, vb⟩))
    (successor_windows rx pow) seed un
  have db' : Sub M δ B := fun x dx =>
    ZF.v_ordinal_mem_l I₀ Z rank ((v_ordinal_l I₀ rank).transitive δ db x dx)
  refine ⟨Y, hy, ⟨xh, ?_⟩, capture_transfer (v_transitive_l I₀ vr) below seed eq cap⟩
  intro x lowx xy
  have xr : M.mem x R := by
    obtain ⟨β, _, hd, W, vw, xw⟩ := lowx
    exact v_transitive_l I₀ vr W (ZF.v_mem_l I₀ Z vw vr hd) x xw
  have xn := seed.left x ((eq x).mpr ⟨xy, xr⟩)
  exact tr.left x (ext.2 x (lowx.trace tr db') xn)

end UltimateL.CaptureModel
