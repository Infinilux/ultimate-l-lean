import ColumnDigitQuery
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Internal Descriptive
open UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.RouteOrdGame
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M N:Structure.{0}} (Z:M.Models ZF) (W:N.Models ZF) (e:FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "I" => kp_pair_l (ZF.modelsKP W)
set_option maxHeartbeats 2600000

include W in
/-- The read uses only S and the actual original argument x. Its target
may omit almost all reals: literal L(S,c) truth is enough. -/
theorem vp_digit_function_down {w z S x:N.Domain} {R y:M.Domain}
    (allOrd:∀a,M.IsOrdinal a→∃b,N.IsOrdinal b∧e.map b=a)
    (hw:N.IsOmega w) (zero:∀a,¬N.mem a z)
    (real:Baire_d J (e.map w) R) (xr:M.mem (e.map x) R) (yr:M.mem y R)
    (φ:Formula 1 2) (cl:φ.FreeClosed)
    (read:∀n m p c,M.mem n (e.map w)→M.mem m (e.map w)→M.mem p R→M.mem c R→
      Rd_entry_d (e.map z) m p→Shift (e.map w) p (e.map x)→
      Rd_entry_d (e.map z) n c→Shift (e.map w) c p→
      (Formula.satisfies (⟨fun i=>[e.map S,c].get i,fun _=>e.map S⟩:Env M 2) (vpPay_m φ)↔Rd_entry_d n m y)) :
    ∃t:N.Domain,e.map t=y := by
  let inner:Im_d e.map:=⟨e.inj,e.full,fun a oa=>(allOrd a oa).imp fun b h=>h.2⟩
  have entry:=image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  have fx:=function_down Z W e ((real.2 (e.map x)).mp xr)
  obtain ⟨R₀,real₀⟩:=baire_exists_l I W hw
  have xr₀: N.mem x R₀:=(real₀.2 x).mpr fx
  let ρ:Env N 4:=⟨fun i=>[w,z,S,x].get i,fun _=>x⟩
  have pack {n m p c:N.Domain} (nw:N.mem n w) (mw:N.mem m w)
      (pf:Fn0_d w w p) (cf:Fn0_d w w c) (mp:Rd_entry_d z m p) (px:Shift w p x)
      (nc:Rd_entry_d z n c) (cp:Shift w c p) :
      Formula.satisfies (⟨fun i=>[S,c].get i,fun _=>S⟩:Env N 2) (vpPay_m φ) ↔
        Rd_entry_d (e.map n) (e.map m) y := by
    have fp:=image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full (fn0_function_l (ZF.modelsKP W) pf)
    have fc:=image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full (fn0_function_l (ZF.modelsKP W) cf)
    have localPay := vpPay_image Z W e allOrd φ cl (⟨fun i=>[S,c].get i,fun _=>S⟩:Env N 2)
    have epay : Formula.satisfies (image_env_l e.map (⟨fun i=>[S,c].get i,fun _=>S⟩:Env N 2)) (vpPay_m φ) ↔
        Formula.satisfies (⟨fun i=>[e.map S,e.map c].get i,fun _=>e.map S⟩:Env M 2) (vpPay_m φ) :=
      Formula.closed_env_l _ (vpPay_closed φ cl) (funext (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))))
    exact localPay.trans (epay.trans (read (e.map n) (e.map m) (e.map p) (e.map c)
      (e.mem.mpr nw) (e.mem.mpr mw) ((real.2 _).mpr fp) ((real.2 _).mpr fc)
      ((entry z m p).mp mp) ((shift_image Z W inner).mp px)
      ((entry z n c).mp nc) ((shift_image Z W inner).mp cp)))
  have bit (n m:N.Domain) (nw:N.mem n w) (mw:N.mem m w) :
      (vpDigitQuery φ cl).denote ρ n m↔Rd_entry_d (e.map n) (e.map m) y := by
    rw [show (vpDigitQuery φ cl).denote ρ n m = _ from propext (vp_digit_query_read W φ cl w z S x n m)]
    constructor
    · rintro ⟨p,c,pf,cf,mp,px,nc,cp,yes⟩
      exact (pack nw mw pf cf mp px nc cp).mp yes
    · intro yes
      obtain ⟨p,pr,mp,px⟩:=prepend_real W real₀ zero mw xr₀
      obtain ⟨c,cr,nc,cp⟩:=prepend_real W real₀ zero nw pr
      have pf:=fn0_of_function_l (ZF.modelsKP W) ((real₀.2 p).mp pr)
      have cf:=fn0_of_function_l (ZF.modelsKP W) ((real₀.2 c).mp cr)
      exact ⟨p,c,pf,cf,mp,px,nc,cp,(pack nw mw pf cf mp px nc cp).mpr yes⟩
  obtain ⟨L,lr⟩:=vp_direct_binary_table W (vpDigitQuery φ cl) ρ w w
  have fy: M.IsSetFunctionFromTo J y (e.map w) (e.map w):=(real.2 y).mp yr
  obtain ⟨P,prod⟩:=ZF.exists_cartesianProduct W I w w
  obtain ⟨t,tr⟩:=KP.intersection_exists_d (ZF.modelsKP W) L P
  refine ⟨t,Z.1.eq_of_same_members (e.map t) y fun q=>?_⟩
  constructor
  · intro qt
    obtain ⟨p,pt,rfl⟩:=(e.full t q).mp qt
    obtain ⟨pl,pp⟩:=(tr p).mp pt
    obtain ⟨n,nw,m,mw,pnm⟩:=(prod p).mp pp
    have old:= (bit n m nw mw).mp ((lr n m).mp ⟨p,pnm,pl⟩).2.2
    obtain ⟨r,rnm,ry⟩:=old
    have pe : KPair_d M (e.map p) (e.map n) (e.map m):=
      image_kpair_l e.map e.full pnm
    exact (J.unique pe rnm) ▸ ry
  · intro qy
    obtain ⟨a,b,ab⟩:=fy.1.1 q qy
    have aq:Rd_entry_d a b y:=⟨q,ab,qy⟩
    obtain ⟨n,nw,rfl⟩:=(e.full w a).mp (fy.input_mem_of_pairMember aq)
    obtain ⟨m,mw,rfl⟩:=(e.full w b).mp (fy.output_mem_of_pairMember aq)
    obtain ⟨p,pnm,pl⟩:=(lr n m).mpr ⟨nw,mw,(bit n m nw mw).mpr aq⟩
    have pe : KPair_d M (e.map p) (e.map n) (e.map m):=
      image_kpair_l e.map e.full pnm
    have eq := J.unique pe ab
    exact eq ▸ e.mem.mpr ((tr p).mpr ⟨pl,(prod p).mpr ⟨n,nw,m,mw,pnm⟩⟩)
#print axioms vp_digit_function_down
end UltimateL.RouteCol




