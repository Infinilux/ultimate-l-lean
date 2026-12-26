import ColumnZhuFactorActualCollapse
import ColumnFactorTraceRead
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M E : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem zhu_factor_trace_read (e : FullMap M E) {w R S A c o V F X P L g ft fa fb y : M.Domain}
    {H Q h B a : E.Domain}
    (real : Baire_d J w R) (cr : M.mem c R) (yr : M.mem y R)
    (pc : ZhuBodyLaw R P (fun p=>E.mem (e.map p) H))
    (order : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset p q)
    (gen : Generic_d M P L P (fun p=>E.mem (e.map p) H))
    (hits:∀y,M.mem y R→∃p,E.mem (e.map p) H∧∀x,M.mem x p→RelLe S y x)
    (secs : RelSectionSet R F V X) (tx : M.mem ft X) (bx : M.mem fb X)
    (read : FactorCollapseRead e X H Q h B)
    (gv : FactorValue e Q h g (e.map y)) (av : FactorValue e Q h fa a)
    (gh : ∀x,M.mem x R → RelLe S y x → Rd_entry_d x y g)
    (dat : ∀ x t' a' b',Rd_entry_d x t' ft → Rd_entry_d x a' fa → Rd_entry_d x b' fb →
      FactorTraceValue (M:=M) S R A c o x a') :
    E.mem (e.map y) a ↔ M.mem y A := by
  obtain ⟨p,pg,pcx⟩ := hits c cr
  obtain ⟨q,qg,qyx⟩ := hits y yr
  obtain ⟨r,rg,rp,rq⟩ := gen.directed p q pg qg
  have sub v (vg : E.mem (e.map v) H) := (pc.sub v (gen.proper v vg).1)
  have hit x (xr : M.mem x r) : RelLe S c x ∧ RelLe S y x :=
    ⟨pcx x (((order r p).mp rp).2.2 x xr),qyx x (((order r q).mp rq).2.2 x xr)⟩
  have val x a' (xr : M.mem x r) (xa : Rd_entry_d x a' fa) : M.mem y a' ↔ M.mem y A := by
    obtain ⟨t',_,xt⟩ := ((secs ft).mp tx).1.2.1 x (sub r rg x xr)
    obtain ⟨b',_,xb⟩ := ((secs fb).mp bx).1.2.1 x (sub r rg x xr)
    rcases dat x t' a' b' xt xa xb with ⟨cx,h⟩|⟨nc,_⟩
    · exact (h y).trans (and_iff_left ⟨yr,(hit x xr).2⟩)
    · exact (nc (hit x xr).1).elim
  refine (read.mem_read g fa (e.map y) a gv av).trans ?_
  constructor
  · rintro ⟨u,ug,h⟩
    obtain ⟨v,vg,vr,vu⟩ := gen.directed r u rg ug
    obtain ⟨x,xv⟩ := zhu_body_nonempty Z real pc (gen.proper v vg).1
    have xr := ((order v r).mp vr).2.2 x xv
    obtain ⟨z,a',xz,xa,za⟩ := h x (((order v u).mp vu).2.2 x xv)
    have eq := (fn0_function_l K ((secs g).mp (read.bounds g (e.map y) gv).1).1).1.2 x z y xz
      (gh x (sub r rg x xr) (hit x xr).2)
    exact (val x a' xr xa).mp (eq ▸ za)
  · intro ya
    refine ⟨r,rg,fun x xr=>?_⟩
    obtain ⟨a',_,xa⟩ := ((secs fa).mp (read.bounds fa a av).1).1.2.1 x (sub r rg x xr)
    exact ⟨y,a',gh x (sub r rg x xr) (hit x xr).2,xa,(val x a' xr xa).mpr ya⟩

#print axioms zhu_factor_trace_read
end UltimateL.RouteCol
